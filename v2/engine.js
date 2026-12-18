/* Browser adapter for the v2.0.0 solver. Input strings are validated in both
   threads. Q and construct are the release's BigInt arithmetic and verifier. */
"use strict";
importScripts("./solver/exterior_exact.js");

function rational(value) {
  if (typeof value !== "string" ||
      !/^[+-]?(?:\d+(?:\/\d+)?|\d*\.\d+|\d+\.)$/.test(value)) throw Error("Invalid rational");
  if (!value.includes(".")) return Q.of(value);
  const [a,b] = value.split(".");
  return new Q(BigInt(a+b),10n**BigInt(b.length));
}
function traceZero(l) {
  return l[0].cmp(Z)>=0 && l[0].cmp(l[4].neg())>=0 && sum(l).eq(Z) &&
         l[1].add(l[4]).cmp(Z)<=0 && sum(l.map(x=>x.mul(x).mul(x))).cmp(Z)>=0;
}
// The first tests of sniep5.solve need only rational arithmetic.
// No WASM download for these paths, including the exterior construction.
function dispatch(l) {
  const [p,,r,s,t]=l, tau=sum(l);
  const out={spectrum:l.map(x=>x.str()),scope:"SNIEP5 Theorem 1.1, rational eigenvalues"};
  if (p.cmp(Z)<0 || p.cmp(t.neg())<0 || tau.cmp(Z)<0 || p.add(r).add(s).cmp(Z)<0)
    return {...out,status:"UNSAT",branch:"necessary_conditions"};
  if (tau.eq(Z)) return {...out,status:traceZero(l)?"SAT":"UNSAT",branch:"zero_trace",
    matrix_generator:"not implemented; classical zero-trace theorem"};
  if (r.cmp(tau)<=0) return {...out,status:"SAT",branch:"exterior",certificate:construct(out.spectrum)};
  const u=tau.div(5n), shifted=l.map(x=>x.sub(u));
  if (traceZero(shifted)) return {...out,status:"SAT",branch:"Z",u:u.str(),shifted:shifted.map(x=>x.str()),
    matrix_generator:"not implemented; add uI to a zero-trace realization"};
  return null;
}

const progress = (stage,detail="") => postMessage({stage,detail});
const runtimeUrl = "https://cdn.jsdelivr.net/pyodide/v0.29.3/full/";
const wheelUrl = "https://files.pythonhosted.org/packages/a2/09/77d55d46fd61b4a135c444fc97158ef34a095e5681d0a6c10b75bf356191/sympy-1.14.0-py3-none-any.whl";
const solverFiles=["sniep5.py","core_solver.py","weak_fixed_shift.py","source/hermite_fiber.py","source/dyadic_fiber.py"];
let runtime;

async function fetchBytes(url) {
  const response=await fetch(url);
  if (!response.ok) throw Error("HTTP "+response.status+" for "+url);
  return new Uint8Array(await response.arrayBuffer());
}
async function boot() {
  progress("loading");
  importScripts(runtimeUrl+"pyodide.js");
  const [py,wheel,...files]=await Promise.all([
    loadPyodide({indexURL:runtimeUrl,stdout:line=>{
      if (line.startsWith("projection ")) progress("factor");
      if (line.startsWith("fiber ")) progress("fiber");
    }}),
    fetchBytes(wheelUrl),...solverFiles.map(name=>fetchBytes("./solver/"+name))
  ]);
  progress("sympy");
  const digest=new Uint8Array(await crypto.subtle.digest("SHA-256",wheel));
  const hex=Array.from(digest,c=>c.toString(16).padStart(2,"0")).join("");
  if (hex!=="e091cc3e99d2141a0ba2847328f5479b05d94a6635cb96148ccb3f34671bd8f5")
    throw Error("SymPy wheel hash mismatch");
  await py.loadPackage("mpmath");
  py.FS.mkdirTree("/work/source");
  py.unpackArchive(wheel,"zip",{extractDir:"/work"});
  solverFiles.forEach((name,i)=>py.FS.writeFile("/work/"+name,files[i]));
  py.globals.set("report_stage",progress);
  py.runPython(`
import sys, json
sys.path.insert(0, '/work')
sys.set_int_max_str_digits(0)
import sympy
assert sympy.__version__ == '1.14.0'
import sniep5
_original_core = sniep5.solve_core
def _report_core(*args, **kwargs):
    report_stage('core')
    return _original_core(*args, **kwargs)
sniep5.solve_core = _report_core
`);
  return py;
}
async function solve(values) {
  if (!Array.isArray(values) || values.length!==5) throw Error("Expected five entries");
  const l=sort(values.map(rational));
  const info={trace:sum(l).str(),cubic:sum(l.map(x=>x.mul(x).mul(x))).str(),
    pf:l[0].add(l[4]).str(),mn:l[0].add(l[2]).add(l[3]).str()};
  let result=dispatch(l);
  if (!result) {
    runtime ??= boot();
    const py=await runtime;
    progress("reflection");
    py.globals.set("spectrum_json",JSON.stringify(l.map(x=>x.str())));
    result=JSON.parse(py.runPython("json.dumps(sniep5.solve(json.loads(spectrum_json)))"));
  }
  postMessage({result,info});
}
self.onmessage=({data})=>solve(data).catch(error=>{
  runtime=undefined;
  postMessage({error:String(error)});
});
