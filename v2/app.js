"use strict";
const $=id=>document.getElementById(id);
const fields=Array.from(document.querySelectorAll("#inputs input"));
const examples=[
  ["Example · exact matrix","示例 · 精确矩阵","5 3 2 -3 -4"],
  ["Trace zero","迹为零","4 -1 -1 -1 -1"],
  ["Trace zero · rejection","迹为零 · 拒绝","7 6 1 -7 -7"],
  ["Necessary conditions","必要条件不满足","1 1 1 -1 -2"],
  ["Z · shifted spectrum","Z · 平移谱","101 31 21 -69 -79"],
  ["R · endpoint r = 0","R · 端点 r = 0","1 2/5 2/5 -169/310 -9/10"],
  ["R · exact boundary","R · 精确边界","140 49 49 -100 -100"],
  ["C · Appendix A","C · 附录 A","1000 363 350 -680 -747"],
  ["All branches fail","所有分支均拒绝","100 49 49 -97 -98"],
  ["Tiny rational entries","极小有理数","1 1/9007199254740992 -1/36028797018963968 -1/36028797018963968 -1"]
];
const slugs=["exterior","trace-zero","trace-reject","necessary","shift","r-endpoint","r-boundary","c","negative","tiny"];
const strings={
  paper:["Preprint","预印本"],lean:["Lean proof","Lean 证明"],
  title:["Symmetric nonnegative inverse eigenvalue problem","五阶对称非负逆特征值问题"],
  question:["Can this <em>spectrum</em> be realized?","这组<em>特征值</em>能实现吗？"],
  intro:["Test whether five rational numbers are the eigenvalues of a real symmetric 5 × 5 matrix with nonnegative entries.","输入五个有理数，判断是否存在一个元素均非负的 5 × 5 实对称矩阵，以它们为全部特征值。"],
  spectrum:["Eigenvalues","特征值"],hint:["Any order. Use integers, fractions (2/5) or finite decimals (0.4).","顺序不限。可输入整数、分数（2/5）或有限小数（0.4）。"],
  link:["Copy example link","复制示例链接"],scroll:["Scroll horizontally to inspect the entire matrix.","左右滑动可查看完整矩阵。"],
  example:["Choose an example","选择示例"],custom:["Custom input","自定义输入"],solve:["Check spectrum","判定可实现性"],
  invalid:["Enter a rational number with a nonzero denominator.","请输入有理数，分母不能为零。"],
  stop:["Stop","停止"],stopped:["Stopped. No verdict was issued.","计算已停止，未作判定。"],
  loading:["Downloading the algebra engine…","正在下载代数计算组件…"],
  sympy:["Preparing SymPy 1.14.0…","正在准备 SymPy 1.14.0…"],
  reflection:["Testing reflection symmetry (R)…","正在检验反射对称分支（R）…"],
  core:["Eliminating variables (C)…","正在进行多项式消元（C）…"],
  factor:["Factoring the projection polynomial (C)…","正在分解投影多项式（C）…"],
  fiber:["Checking algebraic solutions (C)…","正在检验代数解（C）…"],
  loadingNote:["The first R or C test downloads Python and SymPy. Algebraic elimination can take several minutes. Keep this tab open.","首次进入 R 或 C 分支需下载 Python 和 SymPy。代数消元可能需要几分钟，请保持标签页打开。"],
  busy:["Computing…","计算中…"], failed:["Computation interrupted. No verdict. Check your connection and retry, or run the release solver locally.","计算中断，未作判定。请检查网络后重试，或在本地运行发布版程序。"],
  copy:["Copy JSON","复制 JSON"],copied:["Copied","已复制"],manual:["Select and copy below","请在下方手动复制"],save:["Download JSON","下载 JSON"],record:["Solver output","求解器原始输出"],
  SAT:["Realizable","可实现"],UNSAT:["Not realizable","不可实现"],UNKNOWN:["Undetermined","尚未判定"],
  necessary_conditions:["Necessary conditions","必要条件"],zero_trace:["Trace zero","迹为零"],
  exterior:["Exterior region","外部区域"],Z:["Branch Z · Trace shift","分支 Z · 迹平移"],
  R:["Branch R · Reflection symmetry","分支 R · 反射对称"],
  C:["Branch C · Algebraic test","分支 C · 代数检验"],
  C_unresolved:["Branch C · Unresolved","分支 C · 未判定"],
  all_branches_rejected:["All branches rejected","所有分支均拒绝"],
  matrix:["Realizing matrix A","实现矩阵 A"],squares:["Entrywise squares  (Aᵢⱼ²)","各元素的平方 (Aᵢⱼ²)"],
  root:["Take the nonnegative square root of each entry to get A.","逐项取非负平方根即得到 A。"],
  exact:["Exact entries from the reflection test.","由反射检验得到的精确矩阵元素。"],
  privacy:["Runs in your browser. R and C load Pyodide from jsDelivr and SymPy from PyPI. Your inputs stay on this device.","计算在浏览器内完成。R 和 C 分支从 jsDelivr 加载 Pyodide，从 PyPI 加载 SymPy。输入值保留在本机。"],
  method:["How the criterion works","判据如何工作"],theorem:["Theorem 1.1 ↗","定理 1.1 ↗"],source:["Release solver ↗","发布版求解器 ↗"],
  math:[
    `<p>Order the eigenvalues λ₁ ≥ ⋯ ≥ λ₅ and write τ = ∑ λᵢ. Reject if any of λ₁ ≥ 0, λ₁ + λ₅ ≥ 0, τ ≥ 0 or λ₁ + λ₃ + λ₄ ≥ 0 fails.</p>
    <p>When τ = 0, Spector’s criterion also requires λ₂ + λ₅ ≤ 0 and ∑ λᵢ³ ≥ 0. When τ &gt; 0 and λ₃ ≤ τ, an exterior construction gives a realizing matrix.</p>
    <p>For λ₃ &gt; τ &gt; 0, one success suffices. Z tests the list shifted by τ/5. R tests four reflection-symmetric assignments, with at most 43 sign cells each. C checks two equations and seven strict inequalities, with at most 144 distinct admissible parameter pairs.</p>
    <p>Lean formalizes the mathematical criterion over the reals. This separate implementation takes rational inputs, uses exact arithmetic for decisions and provides matrices only when available. The computations here do not run Lean.</p>`,
    `<p>按 λ₁ ≥ ⋯ ≥ λ₅ 排序，记 τ = ∑ λᵢ。若 λ₁ ≥ 0、λ₁ + λ₅ ≥ 0、τ ≥ 0、λ₁ + λ₃ + λ₄ ≥ 0 中任一条件不成立，则不可实现。</p>
    <p>若 τ = 0，Spector 判据还要求 λ₂ + λ₅ ≤ 0 且 ∑ λᵢ³ ≥ 0。若 τ &gt; 0 且 λ₃ ≤ τ，则可直接构造实现矩阵。</p>
    <p>若 λ₃ &gt; τ &gt; 0，以下三项中有一项通过即可。Z 检验各项减去 τ/5 后的零迹谱。R 检验四种反射对称分配，每种至多 43 个符号不变单元。C 检验两个方程和七个严格不等式，至多有 144 对不同的可行参数。</p>
    <p>Lean 形式化证明覆盖实数谱的数学判据。网页独立实现有理数输入的精确判定，在能构造矩阵时展示矩阵。网页计算不运行 Lean。</p>`
  ]
};
let lang=0,worker,answer,stage,started,timer,issue="",copyTimer;
const t=key=>strings[key][lang];
const pick=(en,zh)=>lang?zh:en;
function updateLang() {
  const selected=$("example").value || "0";
  document.documentElement.lang=lang?"zh-Hans":"en";
  document.title=pick("SNIEP₅ · Exact spectrum solver","SNIEP₅ · 五阶精确谱判定");
  document.querySelectorAll("[data-t]").forEach(el=>el.innerHTML=t(el.dataset.t));
  $("language").textContent=pick("中文","English");
  $("language").lang=lang?"en":"zh-Hans";
  $("example").setAttribute("aria-label",t("example"));
  $("example").replaceChildren(new Option(t("custom"),"-1"),...examples.map((x,i)=>new Option(x[lang],i)));
  $("example").options[0].disabled=true;
  $("example").value=selected;
  $("issue").textContent=issue?t(issue):"";
  if (stage) renderProgress();
  if (answer) renderAnswer();
}
function displayMatrix(rows,squares) {
  $("witness").hidden=!rows;
  if (!rows) return;
  $("matrixHeading").textContent=t(squares?"squares":"matrix");
  $("matrixNote").textContent=t(squares?"root":"exact");
  $("matrix").setAttribute("aria-label",$("matrixHeading").textContent);
  $("matrix").replaceChildren();
  rows.forEach(row=>{
    const tr=$("matrix").insertRow();
    row.forEach(value=>{
      const cell=tr.insertCell();
      const radical=/^sqrt\((\d+)\)\/(\d+)$/.exec(value);
      if (radical) {
        const frac=document.createElement("span");
        frac.className="fraction";
        frac.setAttribute("aria-label",value);
        const top=document.createElement("span");
        top.textContent="√"+radical[1];
        const bottom=document.createElement("span");
        bottom.textContent=radical[2];
        frac.append(top,bottom);
        cell.append(frac);
      } else cell.textContent=value.replace(/^(\d+)\*sqrt\((\d+)\)$/,"$1√$2");
      if (value==="0") cell.className="zero";
    });
  });
}
function renderAnswer() {
  const {result:r,info:i}=answer;
  const [p,,middle]=r.spectrum, records=r.reflection?.records, last=records?.at(-1);
  let why="",extra="";
  switch(r.branch) {
    case "necessary_conditions":{
      const failed=[["λ₁",p],["λ₁ + λ₅",i.pf],["τ",i.trace],["λ₁ + λ₃ + λ₄",i.mn]].filter(([,n])=>n.startsWith("-"));
      why=pick("A necessary inequality fails.","必要不等式不成立。");
      extra=failed.map(([expr,n])=>expr+" = "+n+" < 0").join(" · ");
      break;
    }
    case "zero_trace":
      why=r.status==="SAT"?pick("The list satisfies Spector’s trace-zero criterion.","该谱满足 Spector 零迹判据。"):pick("The sum of cubes is negative, violating Spector’s trace-zero criterion.","立方和为负，不满足 Spector 零迹判据。");
      extra="τ = 0   ·   ∑ λᵢ³ = "+i.cubic;
      break;
    case "exterior":
      why=pick(`The third eigenvalue λ₃ = ${middle} does not exceed the trace τ = ${i.trace}. All necessary tests pass.`,`第三特征值 λ₃ = ${middle} 不超过迹 τ = ${i.trace}，且所有必要条件均满足。`);
      extra=pick("The constructed matrix has the required characteristic polynomial, checked exactly.","精确核验通过，构造矩阵的特征多项式符合输入谱。");
      break;
    case "Z":
      why=pick(`Subtracting τ/5 = ${r.u} gives a realizable trace-zero spectrum. Adding (${r.u})I recovers the requested spectrum.`,`每项减去 τ/5 = ${r.u} 后得到可实现的零迹谱，给对应矩阵加上 (${r.u})I 即可还原原谱。`);
      extra="μ = ("+r.shifted.join(", ")+")";
      break;
    case "R":{
      const [lo,hi]=last.r_interval;
      why=pick(`Reflection assignment ${records.length} succeeds. Its partition has ${last.cells} sign cells.`,`第 ${records.length} 种反射分配通过，该分配的参数区间分为 ${last.cells} 个符号单元。`);
      extra=(lo===hi?"r = "+lo:`r ∈ [${lo}, ${hi}]`)+"   ·   τ = "+i.trace;
      break;
    }
    case "C":
      why=pick("Z and all four R tests fail. C finds a common root satisfying all seven strict inequalities.","Z 和四种 R 检验均未通过。C 找到满足七个严格不等式的公共根。");
      extra=pick("Isolating interval","隔离区间")+"   u ∈ ["+r.core.records.at(-1).u_interval.join(", ")+"]";
      break;
    case "all_branches_rejected":
      why=pick("The trace shift and all four reflection tests fail. The remaining algebraic test finds no admissible pair.","迹平移与四种反射检验均未通过。其余代数检验没有找到可行参数对。");
      extra=pick("R sign cells","R 符号单元数")+"   "+records.map(x=>x.cells).join(" / ");
      break;
    default: why=pick("The calculation returned no conclusive decision.","计算未给出确定结论。");
  }
  clearTimeout(copyTimer);
  $("copy").textContent=t("copy");
  $("answer").dataset.status=r.status;
  $("branch").textContent=t(r.branch);
  $("verdict").textContent=t(r.status);
  $("why").textContent=why;
  $("extra").textContent=extra;
  $("ordered").textContent="λ = ("+r.spectrum.join(", ")+")";
  displayMatrix(r.certificate?.entrySquares || last?.matrix_radicals,!!r.certificate);
  $("json").textContent=JSON.stringify(r,null,2);
  $("answer").hidden=false;
  const slug=slugs[$("example").value];
  $("link").hidden=!slug;
  $("link").textContent=t("link");
  if (slug) $("link").dataset.slug=slug;
  if (!navigator.clipboard) $("link").hidden=true;
  measureMatrix();
  $("announce").textContent=t(r.status)+". "+why;
}
function measureMatrix(){
  const holder=$("matrix").parentElement;
  $("scrollNote").hidden=holder.scrollWidth<=holder.clientWidth+1;
}
window.addEventListener("resize",measureMatrix);
function reset(kill=false) {
  clearInterval(timer);
  stage="";
  $("pending").hidden=true;
  $("solve").disabled=false;
  if(kill){worker?.terminate();worker=null;}
}
function renderProgress(){
  $("pending").hidden=false;
  $("stage").textContent=t(stage);
  $("timing").textContent=((performance.now()-started)/1000).toFixed(1)+" s";
}
function invalidate(){
  if ($("solve").disabled) reset(true);
  answer=null;
  $("answer").hidden=true;
  $("record").open=false;
  $("json").textContent="";
  issue="";
  $("issue").textContent="";
  $("announce").textContent="";
  fields.forEach(el=>el.removeAttribute("aria-invalid"));
}
function fail(error){
  reset(true);
  console.error(error);
  issue="failed";
  $("issue").textContent=t(issue);
}
function run() {
  invalidate();
  const values=fields.map(el=>el.value.trim().replaceAll("−","-").replace(/\s*\/\s*/g,"/"));
  let first;
  values.forEach((s,i)=>{
    if(!/^[+-]?(?:\d+(?:\/\d+)?|\d*\.\d+|\d+\.)$/.test(s)||/\/0+$/.test(s)){
      fields[i].setAttribute("aria-invalid","true");
      first??=fields[i];
    }
  });
  if (first){
    issue="invalid";
    $("issue").textContent=t(issue);
    first.focus();
    return;
  }
  try{
    $("solve").disabled=true;
    started=performance.now();
    worker??=new Worker("./engine.js");
    worker.onerror=e=>fail(e.message);
    worker.onmessage=({data})=>{
      if(data.error) return fail(data.error);
      if(data.stage) {stage=data.stage;renderProgress();return;}
      reset();
      answer=data;
      renderAnswer();
    };
    timer=setInterval(()=>{stage||="busy";renderProgress();},250);
    worker.postMessage(values);
  }catch(error){fail(error);}
}
$("solver").onsubmit=e=>{e.preventDefault();run();};
$("stop").onclick=()=>{
  reset(true);
  issue="stopped";
  $("issue").textContent=t(issue);
};
$("language").onclick=()=>{lang=1-lang;updateLang();};
function selectExample(index) {
  $("example").value=String(index);
  const values=examples[index][2].split(" ");
  fields.forEach((el,i)=>el.value=values[i]);
  run();
};
$("example").onchange=e=>{
  const i=Number(e.target.value);
  history.replaceState(null,"","#"+slugs[i]);
  selectExample(i);
};
function fromLink() {
  const index=slugs.indexOf(location.hash.slice(1));
  selectExample(index<0?0:index);
}
window.addEventListener("hashchange",fromLink);
fields.forEach(el=>{
  el.setAttribute("aria-describedby","hint issue");
  el.spellcheck=false;
  el.autocomplete="off";
  el.oninput=()=>{
    if(location.hash) history.replaceState(null,"",location.pathname+location.search);
    $("example").value="-1";
    invalidate();
  };
  el.onpaste=e=>{
    const parts=e.clipboardData.getData("text").trim().replace(/^\(|\)$/g,"").split(/[,，\s]+/);
    if(parts.length===5){
      e.preventDefault();
      fields.forEach((field,i)=>field.value=parts[i]);
      el.oninput();
    }
  };
});
$("link").onclick=async()=>{
  const url=new URL(location.href);
  url.search="";
  url.hash=$("link").dataset.slug;
  try{
    await navigator.clipboard.writeText(url.href);
    $("link").textContent=t("copied");
    setTimeout(()=>$("link").textContent=t("link"),2000);
  }catch{window.prompt(t("link"),url.href);}
};
$("copy").onclick=async()=>{
  const current=answer;
  try{
    await navigator.clipboard.writeText($("json").textContent);
    if(current!==answer)return;
    $("copy").textContent=t("copied");
  }catch{
    if(current!==answer)return;
    $("record").open=true;
    window.getSelection().selectAllChildren($("json"));
    $("copy").textContent=t("manual");
  }
  clearTimeout(copyTimer);
  copyTimer=setTimeout(()=>$("copy").textContent=t("copy"),2500);
};
$("save").onclick=()=>{
  const url=URL.createObjectURL(new Blob([$("json").textContent+"\n"],{type:"application/json"}));
  const link=document.createElement("a");
  link.href=url;
  link.download="sniep5-"+answer.result.branch+".json";
  link.click();
  setTimeout(()=>URL.revokeObjectURL(url),3000);
};
updateLang();
fromLink();
