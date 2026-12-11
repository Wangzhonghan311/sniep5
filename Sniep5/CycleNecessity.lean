module

public import Sniep5.CycleNecessityQ0
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Sniep5

open Matrix Polynomial Filter Set Topology

local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ

/-- The ten entries of the commutator in cycle order. The chord at (n,n+2)
is numbered n. The two distinguished vertices are 0 and 3. -/
private structure CycleEqs (a b u v w x y f g m i j q₁ q₂ q₃ q₄ : ℝ) : Prop where
  c0 : a*f + y*m = w*i
  c1 : u*i = b*g + x*j
  c2 : v*j = y*f
  c3 : (b-a)*i + w*f = u*g
  c4 : x*g = v*m
  r0 : u*q₁ + y*j = v*f
  r1 : v*(q₂-q₁) + u*f = w*g
  r2 : w*(q₃-q₂) + v*g = x*m
  r3 : x*(q₄-q₃) + w*m = y*i
  r4 : x*i = y*q₄ + u*j

private theorem cycleEqs_of_commute {d s : Spec5} {Y : Mat}
    (hs : ∀ n, 0 < s n) (ha : 0 < d 0) (h1 : d 1 = 0) (h2 : d 2 = 0) (h4 : d 4 = 0)
    (hy : IsSymmNonneg5 Y) (hc : stdCycle5 d s * Y = Y * stdCycle5 d s)
    (hp : ∀ i j, stdCycle5 d s i j * Y i j = 0) :
    CycleEqs (d 0) (d 3) (s 0) (s 1) (s 2) (s 3) (s 4)
      (Y 0 2) (Y 1 3) (Y 2 4) (Y 3 0) (Y 4 1) (Y 1 1) (Y 2 2) (Y 3 3) (Y 4 4) := by
  have hz : Y 0 0 = 0 := (mul_eq_zero.mp (hp 0 0)).resolve_left ha.ne'
  have hY := cycle5_certificate_chords hs hy.1 hp
  rw [hY] at hc
  have entry' (i j : Fin 5) := congrArg (fun T : Mat => T i j) hc
  have c0 := entry' 0 2
  have c1 := entry' 1 3
  have c2 := entry' 2 4
  have c3 := entry' 3 0
  have c4 := entry' 4 1
  have r0 := entry' 0 1
  have r1 := entry' 1 2
  have r2 := entry' 2 3
  have r3 := entry' 3 4
  have r4 := entry' 4 0
  simp [stdCycle5,cycle5,chordCycle5,Matrix.mul_apply,Fin.sum_univ_succ,
    h1,h2,h4,hz,show -(1 : Fin 5) = 4 from rfl] at c0 c1 c2 c3 c4 r0 r1 r2 r3 r4
  exact ⟨by linear_combination c0, by linear_combination c1, by linear_combination c2,
    by linear_combination c3, by linear_combination c4, by linear_combination r0,
    by linear_combination r1, by linear_combination r2, by linear_combination r3,
    by linear_combination r4⟩

private theorem cycle_chord_pos {d s : Spec5} {Y : Mat} (hs : ∀ n, 0 < s n)
    (ha : 0 < d 0) (hn : Y ≠ 0) (hy : IsSymmNonneg5 Y)
    (hp : ∀ i j, stdCycle5 d s i j * Y i j = 0)
    (eq : CycleEqs (d 0) (d 3) (s 0) (s 1) (s 2) (s 3) (s 4)
      (Y 0 2) (Y 1 3) (Y 2 4) (Y 3 0) (Y 4 1) (Y 1 1) (Y 2 2) (Y 3 3) (Y 4 4)) :
    0 < Y 3 0 := by
  by_contra! h
  have hi := le_antisymm h (hy.2 3 0)
  obtain ⟨h0,_,h2,_,h4,r0,r1,r2,r3,_⟩ := eq
  rw [hi,mul_zero] at h0
  obtain ⟨hf,hm⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (hy.2 _ _))
    (mul_nonneg (hs 4).le (hy.2 _ _))).mp h0
  have f := (mul_eq_zero.mp hf).resolve_left ha.ne'
  have m := (mul_eq_zero.mp hm).resolve_left (hs 4).ne'
  simp [f,m,(hs _).ne'] at h2 h4
  have q0 := (mul_eq_zero.mp (hp 0 0)).resolve_left ha.ne'
  simp [f,h2,(hs _).ne'] at r0
  simp [f,h4,r0,(hs _).ne'] at r1
  simp [m,h4,r1,(hs _).ne'] at r2
  simp [m,hi,r2,(hs _).ne'] at r3
  apply hn
  rw [cycle5_certificate_chords hs hy.1 hp]
  ext n k
  fin_cases n <;> fin_cases k <;> first | rfl | exact q0 | exact r0 | exact r1 | exact r2
                                        | exact r3 | exact f | exact m | exact hi | exact h2 | exact h4

/-- Adding a common nonnegative diagonal preserves a reflecting realization. -/
theorem ReflectRealizes.shift_add {lam : Spec5} {u : ℝ}
    (h : ReflectRealizes (shiftSpectrum lam u)) (hu : 0 ≤ u) : ReflectRealizes lam := by
  obtain ⟨M,⟨g,e,h,x,y,z,σ,hg,he,hh,hx,hy,hz,hm⟩,hn,hp⟩ := h
  let R := reflect5 g e h x y z
  have hs : HasSpectrum5 R (shiftSpectrum lam u) := by
    change (reflect5 g e h x y z).charpoly = _
    rw [← hm]
    exact (charpoly_submatrix_equiv M σ).trans hp
  let N := reflect5 (g+u) (e+u) (h+u) x y z
  have hN : N = R - (-u) • (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N,R,reflect5,cycle5]
  refine ⟨N,⟨_,_,_,_,_,_,Equiv.refl _,add_nonneg hg hu,add_nonneg he hu,add_nonneg hh hu,
    hx,hy,hz,rfl⟩,⟨reflect5_isSymm ..,reflect5_nonneg _ _ _ _ _ _
      (add_nonneg hg hu) (add_nonneg he hu) (add_nonneg hh hu) hx.le hy.le hz.le⟩,?_⟩
  rw [hN]
  have back : shiftSpectrum (shiftSpectrum lam u) (-u) = lam := by
    funext n
    simp [shiftSpectrum]
  exact back ▸ shiftSpectrum_charpoly hs (-u)

private theorem one_diag_edges {a u v w x y f g m i j q₁ q₂ q₃ q₄ : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hx : 0 < x) (hy : 0 < y)
    (hi : 0 < i) (eq : CycleEqs a 0 u v w x y f g m i j q₁ q₂ q₃ q₄) : u=y ∧ v=x := by
  obtain ⟨c0,c1,c2,c3,c4,r0,r1,r2,r3,r4⟩ := eq
  simp only [zero_mul,zero_add,zero_sub] at c1 c3
  have hprod : u*v*i=x*y*f := by linear_combination v*c1 + x*c2
  have hprod' : u*v*f=x*y*i := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination u*v*c0 + u*y*c4 + x*y*c3 + w*hprod
  have hfi : f=i := by
    apply mul_left_cancel₀ (show u*v+x*y ≠ 0 by positivity)
    linear_combination hprod' - hprod
  subst f
  have hxy := mul_right_cancel₀ hi.ne' hprod
  have ey : y=u*v/x := (eq_div_iff hx.ne').2 (by linear_combination -hxy)
  have ej : j=u*i/x := (eq_div_iff hx.ne').2 (by linear_combination -c1)
  have eg : g=(w-a)*i/u := (eq_div_iff hu.ne').2 (by linear_combination -c3)
  have em : m=x*g/v := (eq_div_iff hv.ne').2 (by linear_combination -c4)
  have tel : (y*j-v*i)/u + (u*i-w*g)/v + (v*g-x*m)/w +
      (w*m-y*i)/x + (x*i-u*j)/y = 0 := by
    field_simp [hu.ne',hv.ne',hw.ne',hx.ne',hy.ne']
    linear_combination v*w*x*y*r0 + u*w*x*y*r1 + u*v*x*y*r2 + u*v*w*y*r3 + u*v*w*x*r4
  rw [em,eg,ej,ey] at tel
  have res : -x^2*a*(v^2-x^2)/(v^2*w)=0 := by
    have factor : i*a*(x^2-v^2)/(u*v*w)=0 := by
      convert tel using 1
      field_simp [hu.ne',hv.ne',hw.ne',hx.ne']
      ring
    calc
      _ = (x^2*u/(v*i))*(i*a*(x^2-v^2)/(u*v*w)) := by
        field_simp [hu.ne',hv.ne',hw.ne',hi.ne']
        ring
      _ = 0 := by rw [factor,mul_zero]
  have sq := one_diag_forces_reflection (x^2) a (v^2) w (by positivity) ha (by positivity) hw res
  have ex := (sq_eq_sq₀ hx.le hv.le).mp sq
  exact ⟨mul_left_cancel₀ hv.ne' (by rw [ex] at hxy; linear_combination hxy),ex.symm⟩

/-- Section 6.1, including certificates with missing chord entries. -/
theorem one_diag {d a : Spec5} {M Y : Mat} (hM : M = stdCycle5 d a)
    (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 ≤ d i)
    (hcard : (Finset.univ.filter (fun i => 0 < M i i)).card = 1)
    (hn : Y ≠ 0) (hy : IsSymmNonneg5 Y) (hc : M*Y=Y*M)
    (hp : ∀ i j, M i j*Y i j=0) : IsReflectCycle5 M := by
  classical
  subst M
  have diag (n : Fin 5) : stdCycle5 d a n n = d n := by fin_cases n <;> rfl
  simp only [diag] at hcard
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hcard
  have unique (j : Fin 5) : 0 < d j ↔ j=k := by
    simpa using (show j ∈ Finset.univ.filter (fun i => 0 < d i) ↔ j ∈ ({k} : Finset _) by rw [hk])
  let σ := rotation5 k
  let s := a ∘ σ
  let D := d ∘ σ
  let T := Y.submatrix σ σ
  have rot := stdCycle5_rotate d a k
  have hD : 0 < D 0 := (unique _).2 (by simp [σ,rotation5])
  have hz (n : Fin 5) (hn : n ≠ 0) : D n = 0 := by
    refine le_antisymm (le_of_not_gt fun h => hn (σ.injective ?_)) (hd _)
    exact ((unique _).1 h).trans (by simp [σ,rotation5])
  have h1 := hz 1 (by decide)
  have h2 := hz 2 (by decide)
  have h3 := hz 3 (by decide)
  have h4 := hz 4 (by decide)
  have hT : IsSymmNonneg5 T := ⟨hy.1.submatrix _,fun _ _ => hy.2 _ _⟩
  have comp : ∀ i j, stdCycle5 D s i j * T i j=0 := by rw [← rot]; exact fun i j => hp _ _
  have comm : stdCycle5 D s*T=T*stdCycle5 D s := by rw [← rot]; exact commute_permute hc σ
  have eq := cycleEqs_of_commute (fun i => ha (σ i)) hD h1 h2 h4 hT comm comp
  have pos := cycle_chord_pos (fun i => ha (σ i)) hD (nonzero_permute hn σ) hT comp eq
  change CycleEqs (D 0) (D 3) _ _ _ _ _ _ _ _ _ _ _ _ _ _ at eq
  rw [h3] at eq
  obtain ⟨h04,h13⟩ := one_diag_edges hD (ha _) (ha _) (ha _) (ha _) (ha _) pos eq
  apply IsReflectCycle5.of_submatrix (σ := σ)
  rw [rot]
  exact reflect_of_parameters D s (fun _ => hd _) (fun _ => ha _) (h1.trans h4.symm)
    (h2.trans h3.symm) h04 h13



/-! ## The forward nonadjacent chart -/

private structure FiveFlow (a b A B C D E l r s Q₁ Q₂ Q₄ : ℝ) : Prop where
  first : a*l*r=C*(1-s)
  second : b*l*s=A*(1-r)
  difference : l*(r-s)=a-b
  diag1 : Q₁=r*(B-E)
  diag2 : Q₂=s*(B-D)
  diag4 : Q₄=E-C*s
  balance : Q₁-Q₂=A*r-C*s
  endBalance : A*r-C*s=D-E
  product : l^2*D*E=A*B*C

private theorem normalize_five_flow {a b u v w x y f g m i j q₁ q₂ q₄ : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hx : 0 < x) (hy : 0 < y) (hi : 0 < i)
    (eq : CycleEqs a b u v w x y f g m i j q₁ q₂ 0 q₄) :
    FiveFlow a b (u^2) (v^2) (w^2) (x^2) (y^2)
      (u*v*w/(x*y)) (x*y*f/(u*v*i)) (x*y*g/(v*w*i))
      (x*y*q₁/i) (x*y*q₂/i) (x*y*q₄/i) := by
  obtain ⟨c0,c1,c2,c3,c4,r0,r1,r2,r3,r4⟩ := eq
  have ej : j=y*f/v := (eq_div_iff hv.ne').2 (by linear_combination c2)
  have em : m=x*g/v := (eq_div_iff hv.ne').2 (by linear_combination -c4)
  rw [ej] at c1 r0 r4
  rw [em] at c0 r2 r3
  field_simp [hv.ne'] at c1 r0 r4 c0 r2 r3
  constructor
  all_goals field_simp [hu.ne',hv.ne',hw.ne',hx.ne',hy.ne',hi.ne']
  · linear_combination c0
  · linear_combination -c1
  · linear_combination c3
  · linear_combination r0
  · linear_combination -r2
  · linear_combination r3
  · linear_combination -r1
  · linear_combination -x*r4-y*r3

/-- Clearing the rational chart. Each positivity check uses a positive power
of G, so the strict guards survive the change of coordinates. -/
theorem BranchC.Hypotheses.polynomialTest {t e2 e3 e4 e5 j z p N B X c : ℝ}
    (h : Hypotheses t e2 e3 e4 e5 j z p N B X c) : PolynomialTest t e2 e3 e4 e5 j := by
  let D := Projection.D0 j t
  let G := Projection.G0 j t
  have hD : 0 < D := by dsimp [D,Projection.D0]; linarith [h.j_pos,h.t_pos]
  have hG : 0 < G := by change 0 < 4*D; positivity
  have hZ : Projection.Zn (1/2) j t e2 e3 = G*z/4 := by
    dsimp [G,Projection.G0,Projection.D0,Projection.Zn,Projection.v0]
    linear_combination h.e3_eq
  have hP : Projection.pn (1/2) j t e2 e3 = G*p := by
    rw [Projection.pn,hZ,h.p_eq]; dsimp [G,Projection.G0]; ring
  have hN : Projection.Nn (1/2) j t e2 e3 = G*N := by
    rw [Projection.Nn,hZ,h.N_eq]; dsimp [G,Projection.G0]; ring
  have hB : Projection.Bn (1/2) (1/3) j t e2 e3 = G*B := by
    rw [Projection.Bn,hP,Projection.v0]
    change (G*p-G*e2-2*G*j*(j+t*(1/2)))*(1/3)=_
    linear_combination -G*h.e2_eq/3
  have hX : Projection.Xn (1/2) (1/3) j t e2 e3 e4 = G^2*X := by
    dsimp only [Projection.Xn,Projection.v0]
    rw [hB,hP,hZ]
    change (G*B+G*j*(j+t*(1/2)))^2-(G*z/4)*G*(j+t*(1/2))^2-
      G*p*(G*B)+(G*B)^2-e4*G^2=_
    linear_combination -G^2*h.e4_eq
  have hg : Projection.dn (1/2) (1/3) j t e2 e3 e4 = G^3*g B N X := by
    rw [Projection.dn,hB,hN,hX,g]; ring
  have hJ : Projection.Jn (1/2) (1/3) j t e2 e3 e4 = G^3*J B N X := by
    rw [Projection.Jn,hg,hB,hN,hX,J]; ring
  have hgp : 0 < g B N X := by
    have hNp := h.N_pos
    have hBp : 0 < B := by linarith [h.B_sub_N_pos]
    have hXp := h.X_pos
    unfold g; positivity
  have hc := h.c0_eq
  unfold center at hc
  field_simp [h.t_pos.ne',hgp.ne'] at hc
  unfold PolynomialTest
  dsimp only
  rw [Projection.Hn,Projection.Kn,hB,hN,hP,hX,hZ,hg,hJ]
  change _ ∧ _ ∧ 0 < j ∧ 0 < G*z/4 ∧ 0 < G*p ∧ 0 < G*N ∧ 0 < G*B-G*N ∧
    0 < G^2*X ∧ 0 < t^2*(G^3*g B N X)*G-2*(G*p)*(G^3*J B N X)
  obtain ⟨ht,hj,hz,hp,hn,hbn,hx,hc0,_,_,_,_,_,_,hHz,hKz⟩ := h
  refine ⟨?_,?_,hj,by positivity,by positivity,by positivity,?_,by positivity,?_⟩
  · unfold Hc at hHz
    change t*(G*N)*(e5*G^2-G*B*t*(G*B+G*N))*G-4*(G*B)*(G*z/4)*((G^2*X)-(G*N)^2)-
      G^3*g B N X*(t*j*G+2*(G*z/4))=0
    linear_combination G^4*hHz
  · unfold Kc at hKz
    linear_combination G^7*hKz
  · rw [← mul_sub]; positivity
  · have heq : t^2*(G^3*g B N X)*G-2*(G*p)*(G^3*J B N X) = G^4*2*t*g B N X*c := by
      linear_combination -G^4*hc
    rw [heq]; positivity


open BranchC in
/-- Solve the two ring balances after fixing the chord scale. At k=b the
three remaining normalized certificate diagonals all vanish. -/
private theorem flow_to_chart {b h A B C D E l r s Q₁ Q₂ Q₄ : ℝ}
    (hb : 0 < b) (hh : 0 < h) (hA : 0 < A) (hl : 0 < l) (hs : 0 < s)
    (hBp : 0<B) (hQ : 0 ≤ Q₁) (hQ4 : 0 ≤ Q₄)
    (flow : FiveFlow (b+h) b A B C D E l r s Q₁ Q₂ Q₄) :
    ∃ k L : ℝ, 0 < k ∧ h < L ∧ k ≤ b ∧ l=k+L ∧
      A=edgeA b k L h ∧ C=edgeC (b+h) k L h ∧
      D=edgeD B (L*(L-h)) b k h ∧ E=edgeE B (L*(L-h)) b k ∧
      (b+h)*(L*(L-h))/(k+h) ≤ E ∧
      D*E*(k*(k+h))=B*((b+h)*b)*(L*(L-h)) ∧
      (k=b → Q₁=0 ∧ Q₂=0 ∧ Q₄=0) := by
  let L := l*r
  let k := l-L
  have hL : L-h=l*s := by dsimp [L]; linear_combination flow.difference
  have hL' : h<L := by linarith [mul_pos hl hs]
  have hr : r<1 := by
    have eq := flow.second
    have := pos_of_mul_pos_right (eq ▸ mul_pos (mul_pos hb hl) hs) hA.le
    linarith
  have hk : 0<k := by dsimp [k,L]; linarith [mul_pos hl (sub_pos.mpr hr)]
  have hkh : 0<k+h := by linarith
  have hsum : l=k+L := by dsimp [k]; ring
  have rr : r=L/(k+L) := (eq_div_iff (hsum ▸ hl.ne')).2 (by rw [← hsum]; dsimp [L]; ring)
  have ss : s=(L-h)/(k+L) := (eq_div_iff (hsum ▸ hl.ne')).2 (by rw [← hsum,hL]; ring)
  obtain ⟨first,second,_,q1,q2,q4,bal,ends,prod⟩ := flow
  rw [rr,ss,hsum] at first second
  have hkl : k+L ≠ 0 := hsum ▸ hl.ne'
  field_simp [hkl] at first second
  have eA : A=edgeA b k L h := (eq_div_iff hk.ne').2 (by linear_combination -second)
  have eC : C=edgeC (b+h) k L h := (eq_div_iff hkh.ne').2 (by linear_combination -first)
  let N := L*(L-h)
  have hN : 0<N := mul_pos (by linarith) (sub_pos.mpr hL')
  let D' := edgeD B N b k h
  let E' := edgeE B N b k
  have delta : A*r-C*s=D'-E' := by
    rw [rr,ss,eA,eC]
    dsimp [D',E',N,edgeD,edgeE,edgeA,edgeC]
    field_simp [hk.ne',hkh.ne',hkl]
    ring
  have balance : r*(B-E')-s*(B-D')=D'-E' := by
    rw [rr,ss]
    dsimp [D',E',edgeD,edgeE]
    field_simp [hk.ne',hkh.ne',hkl]; ring
  rw [q1,q2,ends] at bal
  have hde : D-E=D'-E' := ends.symm.trans delta
  have hrs : r-s ≠ 0 := by
    intro eq
    rw [sub_eq_zero.mp eq] at rr
    rw [ss] at rr
    have := (div_left_inj₀ hkl).1 rr
    linarith
  have hE : E=E' := by
    apply mul_left_cancel₀ hrs
    linear_combination balance-bal + (s-1)*hde
  have hD : D=D' := by linarith
  have hdiff : 0 ≤ B-E := by
    have hr0 : 0<r := by rw [rr]; exact div_pos (by linarith) (hsum ▸ hl)
    exact nonneg_of_mul_nonneg_right (q1 ▸ hQ) hr0
  have hkb : k≤b := by
    rw [hE] at hdiff
    change 0 ≤ B-(B-N*(b-k)/k) at hdiff
    have en : 0 ≤ N*(b-k)/k := by linarith
    have := nonneg_of_mul_nonneg_right (show 0 ≤ N*(b-k) by simpa using (le_div_iff₀ hk).mp en) hN
    linarith
  have cs : C*s=(b+h)*N/(k+h) := by
    rw [ss,eC]
    dsimp [N,edgeC]
    field_simp [hkh.ne',hkl]
  have hp : D*E*(k*(k+h))=B*((b+h)*b)*N := by
    rw [eA,eC,hsum] at prod
    dsimp [edgeA,edgeC] at prod
    field_simp [hk.ne',hkh.ne'] at prod
    dsimp [N]
    linear_combination prod
  refine ⟨k,L,hk,hL',hkb,hsum,eA,eC,hD,hE,by rw [cs] at q4; linarith,hp,?_⟩
  intro kb
  have hB : B=N := by
    rw [hD,hE] at hp
    simp [D',E',edgeD,edgeE,← kb] at hp
    apply mul_left_cancel₀ (mul_ne_zero hBp.ne' (mul_pos hk hkh).ne')
    linear_combination hp
  have deq : D=B := by rw [hD]; simp [D',edgeD,kb]
  have eeq : E=B := by rw [hE]; simp [E',edgeE,kb]
  refine ⟨by simp [q1,eeq],by simp [q2,deq],?_⟩
  rw [q4,eeq,hB,cs,← kb]
  field_simp
  ring

open BranchC in
/-- The positive product fixes the radius and center. The last diagonal
guard then fixes the sign of B−N. -/
private theorem chart_to_polynomial {b h k L B A C D E t e2 e3 e4 e5 : ℝ}
    (hb : 0<b) (hh : 0<h) (hk : 0<k) (hL : h<L) (hB : 0<B)
    (ha : A=edgeA b k L h) (hc : C=edgeC (b+h) k L h)
    (hd : D=edgeD B (L*(L-h)) b k h) (he : E=edgeE B (L*(L-h)) b k)
    (guard : (b+h)*(L*(L-h))/(k+h) ≤ E) (hkb : k<b)
    (prod : D*E*(k*(k+h))=B*((b+h)*b)*(L*(L-h)))
    (ht : t=2*b+h) (h2 : e2=(b+h)*b-A-B-C-D-E)
    (h3 : e3= -b*(A+E)-t*B-(b+h)*(C+D))
    (h4 : e4=A*C+A*D+B*D+B*E+C*E-(b+h)*b*B)
    (h5 : e5=B*((b+h)*D+b*E)+2*((k+L)*D*E)) :
    PolynomialTest t e2 e3 e4 e5 (L-h/2) := by
  let N := L*(L-h)
  let p := (b+h)*b
  let X := (B-D)*(B-E)
  let R := k*(k+h)
  have hn : 0<N := mul_pos (by linarith) (by linarith)
  have hkh : 0<k+h := by linarith
  have hp : 0<p := mul_pos (by linarith) hb
  have htp : 0<t := by linarith
  have hX : X*R=N^2*(b-k)^2 := by
    dsimp only [X,R]; rw [hd,he]; exact edge_difference_product b h k B N hk.ne' hkh.ne'
  have hx : 0<X := pos_of_mul_pos_left (hX ▸ (by positivity : 0<N^2*(b-k)^2)) (mul_pos hk hkh).le
  have hg : 0<g B N X := by unfold g; positivity
  have pr : edgeD B N b k h * edgeE B N b k * R = B*p*N := by rwa [← hd,← he]
  obtain ⟨rad,cent⟩ := forward_reconstruction b h k p B N X hk.ne' hkh.ne'
    (ht ▸ htp.ne') hn.ne' hg.ne' rfl hX pr
  rw [← ht] at cent
  have pz : p=(t^2-h^2)/4 := by rw [ht]; dsimp [p]; ring
  have BN := (e_guard_iff b h k B N hk hkh).mp (he ▸ guard)
  rw [← ht,rad,cent,e_margin _ _ _ _ _ _ htp.ne' hg.ne' (add_pos hB hn).ne' pz] at BN
  have ge : 0≤B-N := nonneg_of_mul_nonneg_right
    (show 0 ≤ N*p*(B-N) by simpa using (le_div_iff₀ (add_pos hB hn)).mp BN) (mul_pos hn hp)
  have ne : B≠N := fun eq => hkb.ne (((weak_endpoint_iff b h k B N X hb hh hk hkb.le hB hn
    (he ▸ guard) pr hX).1).mp eq)
  have left := flow_sum_left b h k L B hk.ne'
  have right := flow_sum_right b h k L B hkh.ne'
  rw [← ha,← he] at left
  rw [← hc,← hd] at right
  have h2' : e2=p-(A+E)-B-(C+D) := by dsimp [p]; linear_combination h2
  rw [left,right] at h2' h3
  have e5' := center_e5_pre_elimination b h k L B N hk.ne' hkh.ne'
  dsimp only at e5'
  rw [← hd,← he,show b+h+b=t by linarith] at e5'
  have W : (k+L)*D*E=B*p*(k+L)*N/R := (eq_div_iff (mul_pos hk hkh).ne').2
    (by linear_combination (k+L)*prod)
  rw [← W,← h5,rad] at e5'
  have tk := second_elimination b h k N X hn.ne' hX
  rw [rad,← ht] at tk
  have tk' : t*k=b^2-2*B*p*(X-N^2)/g B N X := by
    rw [tk,reconstructedR]; field_simp [hg.ne',hn.ne']
  apply Hypotheses.polynomialTest (z := h^2) (p := p) (N := N) (B := B) (X := X) (c := k+h/2)
  refine ⟨htp,by linarith,by positivity,hp,hn,lt_of_le_of_ne ge (by intro h; apply ne; linarith),
    hx,by linarith,by dsimp [N]; ring,pz,?_,?_,?_,cent,?_,?_⟩
  · rw [ht,h2']; ring
  · rw [ht] at *
    rw [h2',h3]; dsimp [p]; ring
  · have eq : e4=(A+E)*(C+D)-X-p*B+B^2 := by dsimp [X,p]; linear_combination h4
    rw [eq,left,right,ht]; ring
  · apply center_e5_elimination t (L-h/2) h b k L p B N X e5 hg.ne' hB.ne' hp.ne' hn.ne'
      (by ring) e5' tk' (by dsimp [p]; ring) ht
  · have id := reconstruction_K_identity t (h^2) p B N X htp.ne' hg.ne' pz
    rw [← cent,← rad] at id
    rw [show (k+h/2)^2-h^2/4-k*(k+h)=0 by ring] at id
    have zero := (div_eq_zero_iff.mp id.symm).resolve_right (by positivity)
    exact (mul_eq_zero.mp zero).resolve_left hp.ne'


private theorem nonadj_equal {a A B C D E l r s Q₁ Q₂ Q₄ : ℝ} (ha : 0<a)
    (_hA : 0<A) (hl : 0<l) (eq : FiveFlow a a A B C D E l r s Q₁ Q₂ Q₄) :
    A=C ∧ D=E := by
  have h := eq.difference
  rw [sub_self,mul_eq_zero] at h
  have rs := sub_eq_zero.mp (h.resolve_left hl.ne')
  subst s
  have hlt : 1-r ≠ 0 := by
    intro hr
    have h := eq.second
    rw [show r=1 by linarith] at h
    nlinarith only [h,mul_pos ha hl]
  have ac := mul_right_cancel₀ hlt (eq.second.symm.trans eq.first)
  exact ⟨ac,by have h := eq.endBalance; rw [ac,sub_self] at h; linarith⟩

private theorem nonadj_zero {a b A B C D E l r Q₁ Q₂ Q₄ : ℝ} (hA : 0<A) (hB : 0<B)
    (hab : b<a) (eq : FiveFlow a b A B C D E l r 0 Q₁ Q₂ Q₄) :
    C=a*(a-b) ∧ D=B ∧ E=A*a/(a-b) ∧ B=A+E := by
  have rr : r=1 := by
    have h := eq.second
    simp [hA.ne',eq_comm (a := (0:ℝ))] at h
    linarith
  subst r
  obtain ⟨c,_,l',q1,q2,_,bal,ends,prod⟩ := eq
  simp only [mul_one,mul_zero,sub_zero,one_mul,zero_mul] at *
  have db : D=B := by linarith
  refine ⟨by rw [← l',← c],db,?_,by linarith⟩
  apply (eq_div_iff (sub_pos.mpr hab).ne').2
  apply mul_left_cancel₀ (mul_ne_zero hB.ne' (sub_pos.mpr hab).ne')
  rw [db,c.symm,l'] at prod
  linear_combination prod

private theorem low_trace_excludes_small_positive_root {lam : Spec5} {a : ℝ}
    (ho : IsOrdered5 lam) (hp : PerronCondition lam) (hl : StrictLowTrace lam)
    (ha : 0<a) (hat : a ≤ trace5 lam) (hr : (spectrumPolynomial lam).eval a=0) : False := by
  obtain ⟨h10,h21,h32,h43⟩ := ho
  obtain ⟨_,hper⟩ := hp
  obtain ⟨ht,ht2⟩ := hl
  obtain ⟨_,_,hn3,hn4⟩ := strict_low_trace_signs _ _ _ _ _ _ h10 h21 h32 h43
    (trace5_eq lam) (by linarith) ht2 ht
  simp only [spectrumPolynomial,eval_prod,eval_sub,eval_X,eval_C] at hr
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hr
  fin_cases i <;> dsimp at hi <;> linarith

private abbrev CTest (mu : Spec5) (j : ℝ) := BranchC.PolynomialTest (trace5 mu)
  (spectrumCoeff mu 2) (spectrumCoeff mu 3) (spectrumCoeff mu 4) (spectrumCoeff mu 5) j

private def nonadjReflectOrder : Equiv.Perm (Fin 5) where
  toFun := ![1,0,4,3,2]
  invFun := ![1,0,4,3,2]
  left_inv := by decide
  right_inv := by decide

set_option maxHeartbeats 2000000 in
private theorem nonadj_canonical {d s : Spec5} {Y : Mat} {mu : Spec5}
    (hs : ∀ n, 0<s n) (hd : ∀ n, 0≤d n) (ha : 0<d 0) (hb : 0<d 3) (hba : d 3≤d 0)
    (h1 : d 1=0) (h2 : d 2=0) (h4 : d 4=0)
    (hn : Y≠0) (hy : IsSymmNonneg5 Y) (hc : stdCycle5 d s*Y=Y*stdCycle5 d s)
    (hp : ∀ i j, stdCycle5 d s i j*Y i j=0) (spec : HasSpectrum5 (stdCycle5 d s) mu)
    (ho : IsOrdered5 mu) (hlow : StrictLowTrace mu) (ext : IsExtremeSpectrum5 mu) :
    IsReflectCycle5 (stdCycle5 d s) ∨ ∃ j, CTest mu j := by
  have eq := cycleEqs_of_commute hs ha h1 h2 h4 hy hc hp
  have hi := cycle_chord_pos hs ha hn hy hp eq
  have q0 := (mul_eq_zero.mp (hp 0 0)).resolve_left ha.ne'
  have q3 := (mul_eq_zero.mp (hp 3 3)).resolve_left hb.ne'
  rw [q3] at eq
  let A := s 0^2
  let B := s 1^2
  let C := s 2^2
  let D := s 3^2
  let E := s 4^2
  let l := s 0*s 1*s 2/(s 3*s 4)
  let r := s 3*s 4*Y 0 2/(s 0*s 1*Y 3 0)
  let σ := s 3*s 4*Y 1 3/(s 1*s 2*Y 3 0)
  let Q := fun n : Fin 5 => s 3*s 4*Y n n/Y 3 0
  have flow : FiveFlow (d 0) (d 3) A B C D E l r σ (Q 1) (Q 2) (Q 4) :=
    normalize_five_flow (hs 0) (hs 1) (hs 2) (hs 3) (hs 4) hi eq
  have hA : 0<A := sq_pos_of_pos (hs _)
  have hB : 0<B := sq_pos_of_pos (hs _)
  have hl : 0<l := div_pos (mul_pos (mul_pos (hs _) (hs _)) (hs _)) (mul_pos (hs _) (hs _))
  rcases hba.eq_or_lt with equal | less
  · rw [equal] at flow
    obtain ⟨ac,de⟩ := nonadj_equal ha hA hl flow
    have ac' := (sq_eq_sq₀ (hs 0).le (hs 2).le).mp ac
    have de' := (sq_eq_sq₀ (hs 3).le (hs 4).le).mp de
    left
    refine ⟨0,d 0,0,s 0,s 4,s 1,nonadjReflectOrder,le_rfl,ha.le,le_rfl,hs _,hs _,hs _,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | assumption | symm; assumption
  let a := d 0
  let b := d 3
  let h := a-b
  have hh : 0<h := sub_pos.mpr less
  have ab : b+h=a := by dsimp [h]; ring
  have tr : trace5 mu=a+b := by
    rw [← spec.trace_eq]
    simp [stdCycle5,cycle5,Matrix.trace,Matrix.diag,Fin.sum_univ_succ,h1,h2,h4,a,b]
  have matrix_eq : stdCycle5 d s = cycle5 a 0 0 b 0 (Real.sqrt A) (Real.sqrt B)
      (Real.sqrt C) (Real.sqrt D) (Real.sqrt E) := by
    simp [stdCycle5,a,b,A,B,C,D,E,h1,h2,h4,Real.sqrt_sq (hs _).le]
  have hσ : 0≤σ := div_nonneg (mul_nonneg (mul_pos (hs _) (hs _)).le (hy.2 _ _))
    (mul_pos (mul_pos (hs _) (hs _)) hi).le
  rcases hσ.eq_or_lt with zero | pos
  · exfalso
    rw [← zero] at flow
    obtain ⟨c,db,e,be⟩ := nonadj_zero hA hB less flow
    have root := twononadj_v0_charpoly a h A ha hh hA
    change C=a*h at c
    change E=A*a/h at e
    dsimp only at root
    rw [← e,← be,← c,show a-h=b by dsimp [h]; ring] at root
    apply low_trace_excludes_small_positive_root ho (ext.1.perron ho) hlow ha (by rw [tr]; linarith)
    rw [← spec,matrix_eq,db,root]
    simp [a]
  have Qp (n : Fin 5) : 0≤Q n := div_nonneg
    (mul_nonneg (mul_pos (hs _) (hs _)).le (hy.2 _ _)) hi.le
  change FiveFlow a b _ _ _ _ _ _ _ _ _ _ _ at flow
  rw [← ab] at flow
  obtain ⟨k,L,hk,hL,hkb,hkl,eA,eC,eD,eE,guard,prod,endpoint⟩ :=
    flow_to_chart hb hh hA hl pos hB (Qp 1) (Qp 4) flow
  have strict : k<b := lt_of_le_of_ne hkb (by
    intro kb
    obtain ⟨q1,q2,q4⟩ := endpoint kb
    have zz (n : Fin 5) (hz : Q n=0) : Y n n=0 :=
      (mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hi.ne')).resolve_left (mul_pos (hs _) (hs _)).ne'
    apply cycle5_q0_not_extreme rfl hd hs (spec.trace_eq ▸ hlow.1) hn hy hc hp _ spec ext
    intro n
    fin_cases n <;> first | assumption | exact zz _ q1 | exact zz _ q2 | exact zz _ q4)
  have cp := charpoly_cycle5 a b A B C D E hA.le hB.le (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
  rw [← matrix_eq,spec] at cp
  have W : Real.sqrt A*Real.sqrt B*Real.sqrt C*Real.sqrt D*Real.sqrt E=(k+L)*D*E := by
    rw [← hkl]
    dsimp [A,B,C,D,E,l]
    simp only [Real.sqrt_sq (hs _).le]
    field_simp [(hs _).ne']
  dsimp only at cp
  rw [W] at cp
  refine Or.inr ⟨L-h/2,chart_to_polynomial hb hh hk hL hB eA eC eD eE guard strict prod
    (by rw [tr,← ab]; ring) ?_ ?_ ?_ ?_⟩
  all_goals rw [spectrumCoeff,cp]
  all_goals simp only [Nat.reduceSub,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,
    coeff_X_pow,coeff_C]
  all_goals norm_num only [ite_true,ite_false]
  all_goals simp only [ab,tr,b]
  all_goals ring


private def reverse5 : Equiv.Perm (Fin 5) where
  toFun := ![0,4,3,2,1]
  invFun := ![0,4,3,2,1]
  left_inv := by decide
  right_inv := by decide

private def reverseEdge : Fin 5 → Fin 5 := ![4,3,2,1,0]

/-- Either traversal direction of the cycle, starting at k. -/
private def traversal (k : Fin 5) (back : Bool) : Equiv.Perm (Fin 5) :=
  if back then reverse5.trans (rotation5 k) else rotation5 k

private def traversedEdges (s : Spec5) (k : Fin 5) (back : Bool) : Spec5 :=
  if back then (s ∘ rotation5 k) ∘ reverseEdge else s ∘ rotation5 k

set_option maxHeartbeats 1000000 in
private theorem reverse_cycle (d s : Spec5) :
    (stdCycle5 d s).submatrix reverse5 reverse5 =
      stdCycle5 (d ∘ reverse5) (s ∘ reverseEdge) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply,stdCycle5,cycle5,reverse5,reverseEdge]

private theorem traverse (d s : Spec5) (k : Fin 5) (back : Bool) :
    (stdCycle5 d s).submatrix (traversal k back) (traversal k back) =
    stdCycle5 (d ∘ traversal k back) (traversedEdges s k back) := by
  cases back
  · exact stdCycle5_rotate d s k
  · change ((stdCycle5 d s).submatrix (rotation5 k) (rotation5 k)).submatrix reverse5 reverse5 = _
    rw [stdCycle5_rotate,reverse_cycle]
    rfl

/-- Two nonadjacent positive positions in the original matrix-cycle order. -/
def TwoNonadjDiag (d : Spec5) : Prop :=
  ∃ i j : Fin 5, i≠j ∧ i+1≠j ∧ j+1≠i ∧ ∀ n, 0<d n ↔ n=i ∨ n=j

/-- Two adjacent positive positions in the original matrix-cycle order. -/
def TwoAdjDiag (d : Spec5) : Prop :=
  ∃ k : Fin 5, ∀ n, 0<d n ↔ n=k ∨ n=k+1

private theorem nonadj_order {d : Spec5} (h : TwoNonadjDiag d) :
    ∃ k back, let D := d ∘ traversal k back
              0<D 0 ∧ 0<D 3 ∧ D 3≤D 0 ∧ ∀ n, n≠0 → n≠3 → ¬0<D n := by
  have geom : ∀ i j : Fin 5, i≠j → i+1≠j → j+1≠i →
      ∃ back, traversal i back 0=i ∧ traversal i back 3=j := by decide
  obtain ⟨i,j,ij,ij',ji',support⟩ := h
  have takeOrder (u v : Fin 5) (uv : u≠v) (uv' : u+1≠v) (vu' : v+1≠u)
      (order : d v ≤ d u) (hs : ∀ n, 0<d n ↔ n=u ∨ n=v) :
      ∃ k back, let D := d ∘ traversal k back
                0<D 0 ∧ 0<D 3 ∧ D 3≤D 0 ∧ ∀ n, n≠0 → n≠3 → ¬0<D n := by
    obtain ⟨back,h0,h3⟩ := geom u v uv uv' vu'
    refine ⟨u,back,?_⟩
    dsimp only [Function.comp_apply]
    rw [h0,h3]
    refine ⟨(hs _).2 (Or.inl rfl),(hs _).2 (Or.inr rfl),order,?_⟩
    intro n hn0 hn3 h
    rcases (hs _).1 h with h | h
    · exact hn0 ((traversal u back).injective (h.trans h0.symm))
    · exact hn3 ((traversal u back).injective (h.trans h3.symm))
  rcases le_total (d j) (d i) with h | h
  · exact takeOrder i j ij ij' ji' h support
  · exact takeOrder j i ij.symm ji' ij' h (fun n => (support n).trans or_comm)

/-- Sections 6.3 and 7.1. The two nonadjacent diagonals may occur in either order. -/
theorem twononadj {M Y : Mat} {d s mu : Spec5} (hM : M=stdCycle5 d s)
    (hs : ∀ n,0<s n) (hd : ∀ n,0≤d n) (pos : TwoNonadjDiag d)
    (spec : HasSpectrum5 M mu) (ho : IsOrdered5 mu) (hlow : StrictLowTrace mu)
    (ext : IsExtremeSpectrum5 mu) (hn : Y≠0) (hy : IsSymmNonneg5 Y)
    (hc : M*Y=Y*M) (hp : ∀ i j, M i j*Y i j=0) :
    IsReflectCycle5 M ∨ ∃ j, BranchC.PolynomialTest (trace5 mu) (spectrumCoeff mu 2)
      (spectrumCoeff mu 3) (spectrumCoeff mu 4) (spectrumCoeff mu 5) j := by
  subst M
  obtain ⟨k,back,h0,h3,h30,hz⟩ := nonadj_order pos
  let π := traversal k back
  let D := d ∘ π
  let S := traversedEdges s k back
  have hS (i : Fin 5) : 0<S i := by cases back <;> exact hs _
  have hrot := traverse d s k back
  have hspec : HasSpectrum5 (stdCycle5 D S) mu := by
    rw [← hrot]; exact (charpoly_submatrix_equiv _ π).trans spec
  have hz' (n : Fin 5) (h : n≠0) (h' : n≠3) : D n=0 := le_antisymm (le_of_not_gt (hz n h h')) (hd _)
  obtain hr | hC := nonadj_canonical hS (fun _ => hd _) h0 h3 h30 (hz' 1 (by decide) (by decide))
    (hz' 2 (by decide) (by decide)) (hz' 4 (by decide) (by decide)) (nonzero_permute hn π)
    ⟨hy.1.submatrix _,fun _ _ => hy.2 _ _⟩ (hrot ▸ commute_permute hc π)
    (by change ∀ i j, stdCycle5 (d ∘ traversal k back) (traversedEdges s k back) i j * _ = 0; rw [← hrot]; exact fun i j => hp _ _) hspec ho hlow ext
  · exact Or.inl (IsReflectCycle5.of_submatrix (hrot.symm ▸ hr))
  · exact Or.inr hC

/-! ## The adjacent-diagonal coefficient chart -/

namespace AdjacentChart

private noncomputable def m (t V S ξ h : ℝ) := V/t-S-h*ξ/t
private noncomputable def edge (t e₂ V S ξ h : ℝ) := (t^2-h^2)/4-e₂-2*m t V S ξ h-S
private noncomputable def four (t e₂ V S ξ h y : ℝ) :=
  let M := m t V S ξ h
  (-e₂*S-M*S-S^2+M^2-ξ^2+ξ*y)
private noncomputable def five (t e₂ V S ξ h y : ℝ) :=
  let M := m t V S ξ h
  ((t+h)*(M+ξ)*(S+y)+(t-h)*(M-ξ)*(S-y))/4+
    Real.sqrt (edge t e₂ V S ξ h)*Real.sqrt (M^2-ξ^2)*Real.sqrt (S^2-y^2)

private noncomputable def Positive (t e₂ V S ξ h y : ℝ) : Prop :=
  0<t+h ∧ 0<t-h ∧ 0<edge t e₂ V S ξ h ∧ 0<m t V S ξ h+ξ ∧
    0<m t V S ξ h-ξ ∧ 0<S-y ∧ 0<S+y

private noncomputable def quintic (t e₂ V f g : ℝ) : ℝ[X] :=
  X^5-C t*X^4+C e₂*X^3+C V*X^2+C f*X-C g

private theorem adjacent_charpoly (a b u v w x y : ℝ) :
    (cycle5 a b 0 0 0 u v w x y).charpoly =
      quintic (a+b) (a*b-u^2-v^2-w^2-x^2-y^2)
        (a*v^2+b*y^2+(a+b)*(w^2+x^2))
        (u^2*w^2+u^2*x^2+v^2*x^2+v^2*y^2+w^2*y^2-a*b*(w^2+x^2))
        (a*v^2*x^2+b*w^2*y^2+2*u*v*w*x*y) := by
  rw [Matrix.charpoly,show (cycle5 a b 0 0 0 u v w x y).charmatrix =
    cycle5 (X-C a) (X-C b) X X X (-C u) (-C v) (-C w) (-C x) (-C y) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.charmatrix,Matrix.scalar,Matrix.diagonal,cycle5]]
  rw [det_cycle5]
  simp only [quintic,map_add,map_sub,map_mul,map_pow,map_ofNat]
  ring

private theorem chart_charpoly {t e₂ V S ξ h y : ℝ} (p : Positive t e₂ V S ξ h y) :
    let B := m t V S ξ h+ξ
    let E := m t V S ξ h-ξ
    let C := (S-y)/2
    let D := (S+y)/2
    let A := edge t e₂ V S ξ h
    (cycle5 ((t+h)/2) ((t-h)/2) 0 0 0 (Real.sqrt A) (Real.sqrt B) (Real.sqrt C)
      (Real.sqrt D) (Real.sqrt E)).charpoly = quintic t e₂ V (four t e₂ V S ξ h y)
        (five t e₂ V S ξ h y) := by
  obtain ⟨ha,hb,hA,hB,hE,hC,hD⟩ := p
  intro B E C D A
  change 0<A at hA
  change 0<B at hB
  change 0<E at hE
  have ht : t≠0 := by linarith
  have hc : 0<C := half_pos hC
  have hd : 0<D := half_pos hD
  have be : Real.sqrt B*Real.sqrt E=Real.sqrt ((m t V S ξ h)^2-ξ^2) := by
    rw [← Real.sqrt_mul hB.le]; congr 1; dsimp [B,E]; ring
  have cd : 2*Real.sqrt C*Real.sqrt D=Real.sqrt (S^2-y^2) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    have nn : 0 ≤ S^2-y^2 := by nlinarith [mul_pos hC hD]
    rw [Real.sq_sqrt nn]
    simp only [mul_pow,Real.sq_sqrt hc.le,Real.sq_sqrt hd.le]
    dsimp [C,D]; ring
  rw [adjacent_charpoly]
  simp only [Real.sq_sqrt hA.le,Real.sq_sqrt hB.le,Real.sq_sqrt hc.le,Real.sq_sqrt hd.le,
    Real.sq_sqrt hE.le]
  congr 1
  · ring
  · dsimp [A,B,E,C,D,edge]; ring
  · dsimp [B,C,D,E,m]; field_simp [ht]; ring
  · dsimp [four,A,B,C,D,E,edge]; ring
  · dsimp only [five]
    rw [← be,← cd]
    dsimp [B,D,C,E,A]; ring

private noncomputable def ell (c S h y : ℝ) :=
  h*y/2 + Real.sqrt (c-h^2/4)*Real.sqrt (S^2-y^2)

private theorem five_zero {t e₂ V S h y : ℝ} (hB : 0<V/t-S) :
    five t e₂ V S 0 h y = (V/t-S)*(t*S/2+ell (t^2/4-e₂-2*(V/t-S)-S) S h y) := by
  simp only [five,edge,m,ell,mul_zero,zero_div,sub_zero,add_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,Real.sqrt_sq hB.le]
  rw [show (t^2-h^2)/4-e₂-2*(V/t-S)-S=t^2/4-e₂-2*(V/t-S)-S-h^2/4 by ring]
  ring

private theorem aligned {c S h y : ℝ} (hc : 0<c-h^2/4) (hS : 0<S) (hy : 0<S^2-y^2) :
    let v := Real.sqrt (c-h^2/4)
    let w := Real.sqrt (S^2-y^2)
    let L := ell c S h y
    let d := h/2-v*y/w
    L = S*Real.sqrt c ∨ (L^2 < c*S^2 ∧ d≠0) := by
  intro v w L d
  have vv : v^2=c-h^2/4 := Real.sq_sqrt hc.le
  have ww : w^2=S^2-y^2 := Real.sq_sqrt hy.le
  have hv : 0<v := Real.sqrt_pos.2 hc
  have hw : 0<w := Real.sqrt_pos.2 hy
  have diff : c*S^2-L^2=(h*w/2-v*y)^2 := by
    change c*S^2-(h*y/2+v*w)^2=_
    linear_combination -(w^2+y^2)*vv-c*ww
  by_cases hcross : h*w/2-v*y=0
  · left
    have pos : 0<L := by
      apply pos_of_mul_pos_left (b := w) _ hw.le
      change 0<(h*y/2+v*w)*w
      nlinarith only [mul_pos hv (sq_pos_of_pos hS),show y*(h*w/2-v*y)=0 by rw [hcross,mul_zero],
        show v*(w^2-(S^2-y^2))=0 by rw [ww,sub_self,mul_zero]]
    apply (sq_eq_sq₀ pos.le (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by nlinarith [sq_nonneg h] : 0≤c)]
    rw [hcross] at diff; linarith
  · right
    refine ⟨by linarith [sq_pos_of_ne_zero hcross],?_⟩
    intro eq
    apply hcross
    change h/2-v*y/w=0 at eq
    field_simp [hw.ne'] at eq
    linarith

private theorem ell_deriv {c S h y : ℝ} (hw : 0<S^2-y^2) :
    HasDerivAt (ell c S h) (h/2-Real.sqrt (c-h^2/4)*y/Real.sqrt (S^2-y^2)) y := by
  have id := hasDerivAt_id' y
  have d := (((id.const_mul h).div_const 2).add
    ((((id.pow 2).const_sub (S^2)).sqrt hw.ne').const_mul (Real.sqrt (c-h^2/4))))
  convert d using 1
  · rfl
  · change _ = h*1/2+Real.sqrt (c-h^2/4)*(-(2*y^1*1)/(2*Real.sqrt (S^2-y^2)))
    ring

private abbrev Base := ℝ × ℝ × ℝ
private abbrev Space := Base × ℝ × ℝ

/-- The identity block on (t,e₂,V) and the transverse two-by-two minor. -/
private theorem rank_five {F G : Space → ℝ} {q : Base} {y α β : ℝ}
    (hF : ContDiffAt ℝ 1 F (q,0,y)) (hG : ContDiffAt ℝ 1 G (q,0,y))
    (dFz : HasDerivAt (fun z => F (q,z,y)) α 0)
    (dFy : HasDerivAt (fun w => F (q,0,w)) 0 y)
    (dGy : HasDerivAt (fun w => G (q,0,w)) β y) (ha : α≠0) (hb : β≠0) :
    let f := fun p : Space => (p.1,F p,G p)
    ∃ L : Space ≃L[ℝ] Space, HasStrictFDerivAt f (L : Space →L[ℝ] Space) (q,0,y) := by
  intro f
  let p : Space := (q,0,y)
  let A := fderiv ℝ F p
  let B := fderiv ℝ G p
  have FA : HasFDerivAt F A p := (hF.differentiableAt (by norm_num)).hasFDerivAt
  have GB : HasFDerivAt G B p := (hG.differentiableAt (by norm_num)).hasFDerivAt
  have dz := (hasDerivAt_const (0:ℝ) q).prodMk ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) y))
  have dy := (hasDerivAt_const y q).prodMk ((hasDerivAt_const y (0:ℝ)).prodMk (hasDerivAt_id' y))
  have az : A (0,1,0)=α := (FA.comp_hasDerivAt 0 dz).unique dFz
  have ay : A (0,0,1)=0 := (FA.comp_hasDerivAt y dy).unique dFy
  have by' : B (0,0,1)=β := (GB.comp_hasDerivAt y dy).unique dGy
  let L : Space →L[ℝ] Space := (ContinuousLinearMap.fst ℝ Base (ℝ×ℝ)).prod (A.prod B)
  have strict : HasStrictFDerivAt f L p := hasStrictFDerivAt_fst.prodMk
    ((hF.hasStrictFDerivAt FA (by norm_num)).prodMk (hG.hasStrictFDerivAt GB (by norm_num)))
  have ker : L.toLinearMap.ker=⊥ := by
    apply LinearMap.ker_eq_bot'.2
    rintro ⟨u,z,w⟩ h
    change (u,A (u,z,w),B (u,z,w))=(0,0,0) at h
    have hu := congrArg Prod.fst h
    change u=0 at hu
    subst u
    have e (z w : ℝ) : ((0,z,w) : Space)= z • ((0,1,0) : Space)+w • ((0,0,1) : Space) := by
      ext <;> simp
    have h1 := congrArg (fun p : Space => p.2.1) h
    change A (0,z,w)=0 at h1
    rw [e z w,map_add,map_smul,map_smul,az,ay] at h1
    simp [ha] at h1
    subst z
    have h2 := congrArg (fun p : Space => p.2.2) h
    change B (0,0,w)=0 at h2
    rw [e 0 w,map_add,map_smul,map_smul,by'] at h2
    simp [hb] at h2
    subst w; rfl
  exact ⟨ContinuousLinearEquiv.ofBijective L ker (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker))),strict⟩

private theorem four_z (t e₂ V S h y ds dx : ℝ) :
    HasDerivAt (fun z => four t e₂ V (S+ds*z) (dx*z) h y)
      (ds*(2*S-e₂-3*(V/t))+dx*(y-h*(2*(V/t-S)-S)/t)) 0 := by
  let b := -ds-h*dx/t
  let c := ds*(2*S-e₂-3*(V/t))+dx*(y-h*(2*(V/t-S)-S)/t)
  let c₂ := -b*ds-ds^2+b^2-dx^2
  have eq : (fun z => four t e₂ V (S+ds*z) (dx*z) h y) =
      fun z => four t e₂ V S 0 h y + c*z+c₂*z^2 := by
    funext z; dsimp [four,m,c,c₂,b]; ring
  rw [eq]
  have D := (((hasDerivAt_id' (0:ℝ)).const_mul c).const_add (four t e₂ V S 0 h y)).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul c₂)
  convert D using 1
  norm_num [c]

private noncomputable def liftFour (S h ds dx : ℝ) (p : Space) :=
  four p.1.1 p.1.2.1 p.1.2.2 (S+ds*p.2.1) (dx*p.2.1) h p.2.2
private noncomputable def liftFive (S h ds dx : ℝ) (p : Space) :=
  five p.1.1 p.1.2.1 p.1.2.2 (S+ds*p.2.1) (dx*p.2.1) h p.2.2

private theorem chart_regular {t e₂ V S h y : ℝ}
    (p : Positive t e₂ V S 0 h y)
    (unequal : (ell (t^2/4-e₂-2*(V/t-S)-S) S h y)^2 < (t^2/4-e₂-2*(V/t-S)-S)*S^2)
    (ds dx : ℝ) (transverse : ds*(2*S-e₂-3*(V/t))+dx*(y-h*(2*(V/t-S)-S)/t)≠0) :
    let f := fun p : Space => (p.1,liftFour S h ds dx p,liftFive S h ds dx p)
    ∃ L : Space ≃L[ℝ] Space, HasStrictFDerivAt f (L : Space →L[ℝ] Space) ((t,e₂,V),0,y) := by
  intro f
  obtain ⟨ha,hb,hA,hB,_,hC,hD⟩ := p
  have ht : t≠0 := by linarith
  have bpos : 0<V/t-S := by simpa [m] using hB
  have spos : 0<S := by linarith
  have wpos : 0<S^2-y^2 := by nlinarith [mul_pos hC hD]
  let c := t^2/4-e₂-2*(V/t-S)-S
  have vpos : 0<c-h^2/4 := by dsimp [c]; simp [edge,m] at hA; linarith
  change (ell c S h y)^2<c*S^2 at unequal
  have neq := aligned vpos spos wpos
  have nonzero := (neq.resolve_left (by
    intro eq
    rw [eq,mul_pow,Real.sq_sqrt (by dsimp [c] at *; nlinarith [sq_nonneg h] : 0≤c)] at unequal
    linarith)).2
  refine rank_five (F := liftFour S h ds dx) (G := liftFive S h ds dx) (α := ds*(2*S-e₂-3*(V/t))+dx*(y-h*(2*(V/t-S)-S)/t))
    (β := (V/t-S)*(h/2-Real.sqrt (c-h^2/4)*y/Real.sqrt (S^2-y^2))) ?_ ?_ ?_ ?_ ?_ transverse
    (mul_ne_zero bpos.ne' nonzero)
  · unfold liftFour four m; fun_prop (disch := simpa using ht)
  · unfold liftFive five edge m
    fun_prop (disch := first | simpa using ht | simpa using wpos.ne' |
      simpa [edge,m] using hA.ne' | simpa using (sq_pos_of_pos bpos).ne')
  · exact four_z t e₂ V S h y ds dx
  · simpa [liftFour,four] using hasDerivAt_const y (four t e₂ V S 0 h 0)
  · have eq : (fun w => liftFive S h ds dx ((t,e₂,V),0,w)) =
        fun w => (V/t-S)*(t*S/2+ell c S h w) := by
      funext w
      simp only [liftFive,mul_zero,add_zero]
      exact five_zero bpos
    rw [eq]
    simpa using (((ell_deriv (c := c) (h := h) wpos).const_add (t*S/2)).const_mul (V/t-S))


private noncomputable def data (lam : Spec5) : Space :=
  ((trace5 lam,spectrumCoeff lam 2,-spectrumCoeff lam 3),spectrumCoeff lam 4,spectrumCoeff lam 5)

private noncomputable def poly (p : Space) := quintic p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2

private theorem poly_data (lam : Spec5) : poly (data lam)=spectrumPolynomial lam := by
  rw [spectrumPolynomial_expanded]
  simp only [poly,data,quintic,map_neg]; ring

private theorem poly_inj : Function.Injective poly := by
  rintro ⟨⟨t,e,v⟩,f,g⟩ ⟨⟨T,E,V⟩,F,G⟩ eq
  have coeff (n : ℕ) := congrArg (fun p : ℝ[X] => p.coeff n) eq
  have t' := coeff 4
  have e' := coeff 3
  have v' := coeff 2
  have f' := coeff 1
  have g' := coeff 0
  simp only [poly,quintic,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,
    coeff_C] at t' e' v' f' g'
  norm_num at t' e' v' f' g'
  simp [t',e',v',f',g']

private theorem continuous_data : Continuous data := by
  have aux (s : Finset (Fin 5)) (n : ℕ) :
      Continuous (fun v : Spec5 => (∏ i ∈ s, (X-C (v i))).coeff n) := by
    induction s using Finset.induction_on generalizing n with
    | empty => simp; fun_prop
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi,sub_mul,coeff_sub,coeff_C_mul]
      cases n with
      | zero => simp only [coeff_X_mul_zero]; fun_prop
      | succ n => simp only [coeff_X_mul]; fun_prop
  have coef (n : ℕ) : Continuous (fun v => spectrumCoeff v n) := continuous_const.mul (aux _ _)
  unfold data trace5
  fun_prop

private def Hit (p : Space) := ∃ M : Mat, IsSymmNonneg5 M ∧ M.charpoly=poly p

private theorem hit {t e₂ V S ξ h y : ℝ} (p : Positive t e₂ V S ξ h y) :
    Hit ((t,e₂,V),four t e₂ V S ξ h y,five t e₂ V S ξ h y) := by
  have eq := chart_charpoly p
  obtain ⟨ha,hb,hA,hB,hE,hC,hD⟩ := p
  dsimp only at eq
  refine ⟨_,⟨?_,?_⟩,eq⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> first
      | exact Real.sqrt_nonneg _ | exact (half_pos ha).le | exact (half_pos hb).le | exact le_rfl

private theorem positive_eventually {X : Type*} [TopologicalSpace X] {x : X}
    {t e₂ V S ξ h y : X → ℝ} (ht : ContinuousAt t x) (he : ContinuousAt e₂ x)
    (hV : ContinuousAt V x) (hS : ContinuousAt S x) (hξ : ContinuousAt ξ x)
    (hh : ContinuousAt h x) (hy : ContinuousAt y x)
    (p : Positive (t x) (e₂ x) (V x) (S x) (ξ x) (h x) (y x)) :
    ∀ᶠ w in 𝓝 x, Positive (t w) (e₂ w) (V w) (S w) (ξ w) (h w) (y w) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := p
  have tn : t x ≠ 0 := by linarith
  unfold Positive
  repeat' apply Filter.Eventually.and
  all_goals apply continuousAt_const.eventually_lt _ (by assumption)
  all_goals first | fun_prop | unfold edge m; fun_prop (disch := exact tn) |
    unfold m; fun_prop (disch := exact tn)

private theorem regular_interior {mu : Spec5} {t e₂ V S h y ds dx : ℝ}
    (p : Positive t e₂ V S 0 h y)
    (spec : quintic t e₂ V (four t e₂ V S 0 h y) (five t e₂ V S 0 h y)=spectrumPolynomial mu)
    (unequal : (ell (t^2/4-e₂-2*(V/t-S)-S) S h y)^2 < (t^2/4-e₂-2*(V/t-S)-S)*S^2)
    (transverse : ds*(2*S-e₂-3*(V/t))+dx*(y-h*(2*(V/t-S)-S)/t)≠0) :
    ∀ᶠ nu in 𝓝 mu, RealizableSpec5 nu := by
  let f := fun q : Space => (q.1,liftFour S h ds dx q,liftFive S h ds dx q)
  let q : Space := ((t,e₂,V),0,y)
  obtain ⟨L,strict⟩ := chart_regular p unequal ds dx transverse
  have target : f q=data mu := by
    apply poly_inj
    rw [poly_data]
    simpa [f,q,poly,liftFour,liftFive] using spec
  have pe : ∀ᶠ q' : Space in 𝓝 q, Positive q'.1.1 q'.1.2.1 q'.1.2.2
      (S+ds*q'.2.1) (dx*q'.2.1) h q'.2.2 := by
    apply positive_eventually <;> first | fun_prop | simpa [q] using p
  have image : ∀ᶠ p' in 𝓝 (f q), Hit p' := by
    rw [← strict.map_nhds_eq_of_equiv]
    exact pe.mono (fun _ h => hit h)
  rw [target] at image
  filter_upwards [continuous_data.continuousAt.preimage_mem_nhds image] with nu hnu
  obtain ⟨M,hm,hM⟩ := hnu
  exact ⟨M,hm,hM.trans (poly_data nu)⟩

private theorem not_extreme_of_interior {mu : Spec5} (h : ∀ᶠ nu in 𝓝 mu, RealizableSpec5 nu) :
    ¬ IsExtremeSpectrum5 mu := by
  have cont : ContinuousAt (shiftSpectrum mu) 0 := by unfold shiftSpectrum; fun_prop
  have eq : shiftSpectrum mu 0=mu := by funext n; simp [shiftSpectrum]
  rw [ContinuousAt,eq] at cont
  obtain ⟨δ,hδ,real⟩ := (cont.eventually h).exists_gt
  exact fun ex => ex.2 δ hδ real

/-- Invert (h,y) ↦ (h,ℓ) at a point with nonzero y derivative. -/
private theorem level_curve {c S h y : ℝ} (vpos : 0<c-h^2/4) (wpos : 0<S^2-y^2)
    (nz : h/2-Real.sqrt (c-h^2/4)*y/Real.sqrt (S^2-y^2)≠0) :
    ∃ curve : ℝ → ℝ, ContinuousAt curve h ∧ curve h=y ∧
      ∀ᶠ s in 𝓝 h, ell c S s (curve s)=ell c S h y := by
  let G (p : ℝ×ℝ) := ell c S p.1 p.2
  let f (p : ℝ×ℝ) := (p.1,G p)
  let p := (h,y)
  let A := fderiv ℝ G p
  have smooth : ContDiffAt ℝ 1 G p := by
    unfold G ell
    fun_prop (disch := first | exact vpos.ne' | exact wpos.ne')
  have FA : HasFDerivAt G A p := (smooth.differentiableAt (by norm_num)).hasFDerivAt
  have dy := (hasDerivAt_const y h).prodMk (hasDerivAt_id' y)
  have col : A (0,1)≠0 := ((FA.comp_hasDerivAt y dy).unique (ell_deriv wpos)) ▸ nz
  let B := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod A
  have ker : B.toLinearMap.ker=⊥ := by
    apply LinearMap.ker_eq_bot'.2
    rintro ⟨s,w⟩ eq
    change (s,A (s,w))=(0,0) at eq
    obtain ⟨rfl,hw⟩ := Prod.mk.inj eq
    rw [show ((0,w) : ℝ×ℝ)=w • ((0,1) : ℝ×ℝ) by simp,map_smul] at hw
    simp [col] at hw
    subst w; rfl
  let L := ContinuousLinearEquiv.ofBijective B ker (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker)))
  have strict : HasStrictFDerivAt f (L : (ℝ×ℝ) →L[ℝ] ℝ×ℝ) p :=
    hasStrictFDerivAt_fst.prodMk (smooth.hasStrictFDerivAt FA (by norm_num))
  let inv := strict.localInverse f L p
  let line (s : ℝ) := (s,G p)
  have start : inv (line h)=p := strict.localInverse_apply_image
  have hl : ContinuousAt line h := by unfold line; fun_prop
  have ci : ContinuousAt inv (line h) := strict.to_localInverse.continuousAt
  refine ⟨fun s => (inv (line s)).2,continuous_snd.continuousAt.comp (ci.comp hl),
    congrArg Prod.snd start,?_⟩
  have right : ∀ᶠ s in 𝓝 h, f (inv (line s))=line s := hl.tendsto.eventually strict.eventually_right_inverse
  filter_upwards [right] with s eq
  obtain ⟨hs,he⟩ := Prod.mk.inj eq
  change (inv (line s)).1=s at hs
  change ell c S (inv (line s)).1 (inv (line s)).2=ell c S h y at he
  rwa [hs] at he


private theorem transverse_zero {mu : Spec5} {t e₂ V S h y : ℝ} (ext : IsExtremeSpectrum5 mu)
    (p : Positive t e₂ V S 0 h y)
    (spec : quintic t e₂ V (four t e₂ V S 0 h y) (five t e₂ V S 0 h y)=spectrumPolynomial mu)
    (strict : (ell (t^2/4-e₂-2*(V/t-S)-S) S h y)^2 < (t^2/4-e₂-2*(V/t-S)-S)*S^2) :
    2*S-e₂-3*(V/t)=0 ∧ y-h*(2*(V/t-S)-S)/t=0 := by
  constructor <;> by_contra nz
  · exact not_extreme_of_interior (regular_interior (ds := 1) (dx := 0) p spec strict (by simpa)) ext
  · exact not_extreme_of_interior (regular_interior (ds := 0) (dx := 1) p spec strict (by simpa)) ext

private theorem symmetric_adjacent (a u v w : ℝ) (ha : 0≤a) (hu : 0<u) (hv : 0<v) (hw : 0<w) :
    let N := cycle5 a a 0 0 0 u v w w v
    IsReflectCycle5 N ∧ IsSymmNonneg5 N := by
  intro N
  refine ⟨⟨a,0,0,v,w,u,rotation5 1,ha,le_rfl,le_rfl,hv,hw,hu,?_⟩,?_,?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> first
      | exact ha | exact hu.le | exact hv.le | exact hw.le | exact le_rfl

private theorem reflection_at_upper {mu : Spec5} {t e₂ V S h y : ℝ}
    (p : Positive t e₂ V S 0 h y)
    (spec : quintic t e₂ V (four t e₂ V S 0 h y) (five t e₂ V S 0 h y)=spectrumPolynomial mu)
    (upper : ell (t^2/4-e₂-2*(V/t-S)-S) S h y=S*Real.sqrt (t^2/4-e₂-2*(V/t-S)-S)) :
    ReflectRealizes mu := by
  obtain ⟨ha,hb,hA,hB,_,hC,hD⟩ := p
  let c := t^2/4-e₂-2*(V/t-S)-S
  let B := V/t-S
  have hB' : 0<B := by simpa [B,m] using hB
  have hS : 0<S := by linarith
  have ht : 0<t := by linarith
  have hc : 0<c := by dsimp [c]; simp [edge,m] at hA; nlinarith [sq_nonneg h]
  have p' : Positive t e₂ V S 0 0 0 := by
    simpa [Positive,m,edge,c,B,hB',ht,hS] using
      (show 0<t ∧ 0<t ∧ 0<c ∧ 0<B ∧ 0<B ∧ 0<S ∧ 0<S from ⟨ht,ht,hc,hB',hB',hS,hS⟩)
  have cp := chart_charpoly p'
  let N := cycle5 (t/2) (t/2) 0 0 0 (Real.sqrt c) (Real.sqrt B) (Real.sqrt (S/2))
    (Real.sqrt (S/2)) (Real.sqrt B)
  have spec' : HasSpectrum5 N mu := by
    rw [HasSpectrum5,← spec]
    have four' : four t e₂ V S 0 0 0=four t e₂ V S 0 h y := by simp [four,m]
    have five' : five t e₂ V S 0 0 0=five t e₂ V S 0 h y := by
      rw [five_zero hB',five_zero hB',upper]; simp [ell,Real.sqrt_sq hS.le,mul_comm]
    rw [← four',← five']
    simpa [N,c,B,edge,m] using cp
  obtain ⟨hr,hn⟩ := symmetric_adjacent _ _ _ _ (half_pos ht).le (Real.sqrt_pos.2 hc)
    (Real.sqrt_pos.2 hB') (Real.sqrt_pos.2 (half_pos hS))
  exact ⟨N,hr,hn,spec'⟩

/-- Along the implicit level curve, a persistently vanishing transverse
derivative would force the constant coefficient of P to vanish. -/
private theorem extreme_chart {mu : Spec5} {t e₂ V S h y : ℝ} (ext : IsExtremeSpectrum5 mu)
    (p : Positive t e₂ V S 0 h y)
    (spec : quintic t e₂ V (four t e₂ V S 0 h y) (five t e₂ V S 0 h y)=spectrumPolynomial mu) :
    ReflectRealizes mu := by
  let c := t^2/4-e₂-2*(V/t-S)-S
  let l := ell c S h y
  have ⟨ha,hb,hA,hB,_,hC,hD⟩ := p
  have bpos : 0<V/t-S := by simpa [m] using hB
  have vpos : 0<c-h^2/4 := by dsimp [c]; simp [edge,m] at hA; linarith
  have hS : 0<S := by linarith
  have wpos : 0<S^2-y^2 := by nlinarith [mul_pos hC hD]
  obtain upper | ⟨strict,nz⟩ := aligned vpos hS wpos
  · exact reflection_at_upper p spec upper
  exfalso
  obtain ⟨γ,hγ,hstart,level⟩ := level_curve vpos wpos nz
  have feasible : ∀ᶠ s in 𝓝 h, Positive t e₂ V S 0 s (γ s) := by
    apply positive_eventually <;> first | exact hγ | fun_prop | simpa [hstart] using p
  let k := (2*(V/t-S)-S)/t
  let P : ℝ[X] := (C c-X^2*C (1/4))*(C (S^2)-C (k^2)*X^2)-(C l-C (k/2)*X^2)^2
  have vanishes : ∀ᶠ s in 𝓝 h, P.IsRoot s := by
    filter_upwards [feasible,level] with s ps same
    have spec_s : quintic t e₂ V (four t e₂ V S 0 s (γ s)) (five t e₂ V S 0 s (γ s)) =
        spectrumPolynomial mu := by
      rw [← spec,five_zero bpos,five_zero bpos]
      change ell c S s (γ s)=l at same
      simp only [four,m,mul_zero,zero_div,add_zero,sub_zero,zero_mul,zero_pow (by decide : 2≠0)]
      rw [same]
    have same' : (ell c S s (γ s))^2<c*S^2 := same ▸ strict
    have line := (transverse_zero ext ps spec_s same').2
    have gline : γ s=k*s := by dsimp [k]; linear_combination line
    have ⟨_,_,hAs,_,_,hCs,hDs⟩ := ps
    have v : 0≤c-s^2/4 := by simp [edge,m] at hAs; dsimp [c]; linarith
    have w : 0≤S^2-(γ s)^2 := by nlinarith [mul_pos hCs hDs]
    have scalar : Real.sqrt (c-s^2/4)*Real.sqrt (S^2-(γ s)^2)=l-s*(γ s)/2 := by
      change s*(γ s)/2+_=l at same
      linarith
    have sq := congrArg (fun z : ℝ => z^2) scalar
    rw [mul_pow,Real.sq_sqrt v,Real.sq_sqrt w,gline] at sq
    change P.eval s=0
    simp only [P,eval_sub,eval_mul,eval_C,eval_X,eval_pow]
    linear_combination sq
  have hP := P.eq_zero_of_infinite_isRoot (infinite_of_mem_nhds h vanishes)
  have const := congrArg (Polynomial.eval 0) hP
  simp [P] at const
  change l^2<c*S^2 at strict
  linarith


private theorem equal_edges {d s : Spec5} {Y : Mat} (hs : ∀ i,0<s i)
    (h0 : 0<d 0) (h1 : 0<d 1) (h2 : d 2=0) (h3 : d 3=0) (h4 : d 4=0)
    (hn : Y≠0) (hy : IsSymmNonneg5 Y) (hc : stdCycle5 d s*Y=Y*stdCycle5 d s)
    (hp : ∀ i j,stdCycle5 d s i j*Y i j=0) : s 1=s 4 := by
  have q0 := (mul_eq_zero.mp (hp 0 0)).resolve_left h0.ne'
  have q1 := (mul_eq_zero.mp (hp 1 1)).resolve_left h1.ne'
  have shape := cycle5_certificate_chords hs hy.1 hp
  rw [shape] at hc
  have eq (i j : Fin 5) := congrArg (fun M : Mat => M i j) hc
  have c0 := eq 0 2
  have c1 := eq 1 3
  have c2 := eq 2 4
  have r0 := eq 0 1
  have r1 := eq 1 2
  have r2 := eq 2 3
  have r3 := eq 3 4
  simp [stdCycle5,cycle5,chordCycle5,Matrix.mul_apply,Fin.sum_univ_succ,
    h2,h3,h4,q0,q1,show -(1 : Fin 5) = 4 from rfl] at c0 c1 c2 r0 r1 r2 r3
  have f : Y 0 2≠0 := by
    intro f
    have j : Y 4 1=0 := by simpa [f,(hs _).ne'] using c2
    have c : s 0*Y 3 0 + d 1*Y 1 3=0 := by rw [j] at c1; linear_combination c1
    obtain ⟨ci,cg⟩ := (add_eq_zero_iff_of_nonneg
      (mul_nonneg (hs 0).le (hy.2 _ _)) (mul_nonneg h1.le (hy.2 _ _))).mp c
    have i := (mul_eq_zero.mp ci).resolve_left (hs _).ne'
    have g := (mul_eq_zero.mp cg).resolve_left h1.ne'
    have m : Y 2 4=0 := by simpa [f,i,(hs _).ne'] using c0
    simp [f,g,(hs _).ne'] at r1
    simp [g,m,r1,(hs _).ne'] at r2
    simp [m,i,r2,(hs _).ne'] at r3
    apply hn
    rw [shape]
    ext n k
    fin_cases n <;> fin_cases k <;> first | rfl | assumption
  have square : s 1^2=s 4^2 := by
    apply mul_right_cancel₀ f
    linear_combination s 4*c2 - s 1*r0
  exact (sq_eq_sq₀ (hs _).le (hs _).le).mp square

private theorem canonical {d s mu : Spec5} {Y : Mat} (hs : ∀ i,0<s i)
    (h0 : 0<d 0) (h1 : 0<d 1) (h2 : d 2=0) (h3 : d 3=0) (h4 : d 4=0)
    (spec : HasSpectrum5 (stdCycle5 d s) mu) (ext : IsExtremeSpectrum5 mu)
    (hn : Y≠0) (hy : IsSymmNonneg5 Y) (hc : stdCycle5 d s*Y=Y*stdCycle5 d s)
    (hp : ∀ i j,stdCycle5 d s i j*Y i j=0) : ReflectRealizes mu := by
  have eq := equal_edges hs h0 h1 h2 h3 h4 hn hy hc hp
  let a := d 0
  let b := d 1
  let A := s 0^2
  let B := s 1^2
  let C := s 2^2
  let D := s 3^2
  let t := a+b
  let h := a-b
  let S := C+D
  let y := D-C
  let e₂ := a*b-A-2*B-S
  let V := t*(B+S)
  have ht : t≠0 := (add_pos h0 h1).ne'
  have M : m t V S 0 h=B := by simp [m,V,ht]
  have AA : edge t e₂ V S 0 h=A := by rw [edge,M]; dsimp [e₂,t,h]; ring
  have aa : (t+h)/2=a := by dsimp [t,h]; ring
  have bb : (t-h)/2=b := by dsimp [t,h]; ring
  have cc : (S-y)/2=C := by dsimp [S,y]; ring
  have dd : (S+y)/2=D := by dsimp [S,y]; ring
  have positive : Positive t e₂ V S 0 h y := by
    unfold Positive
    rw [M,AA,add_zero,sub_zero]
    have pa : 0<a := h0
    have pb : 0<b := h1
    exact ⟨by linarith,by linarith,sq_pos_of_pos (hs _),sq_pos_of_pos (hs _),sq_pos_of_pos (hs _),
      by linarith [show 0<C from sq_pos_of_pos (hs 2)],by linarith [show 0<D from sq_pos_of_pos (hs 3)]⟩
  apply extreme_chart ext positive
  have char := chart_charpoly positive
  dsimp only at char
  rw [M,AA,add_zero,sub_zero,aa,bb,cc,dd] at char
  rw [← char]
  change (cycle5 (d 0) (d 1) 0 0 0 (Real.sqrt (s 0^2)) (Real.sqrt (s 1^2))
    (Real.sqrt (s 2^2)) (Real.sqrt (s 3^2)) (Real.sqrt (s 1^2))).charpoly=_
  simpa only [stdCycle5,h2,h3,h4,← eq,Real.sqrt_sq (hs _).le] using
    (show (stdCycle5 d s).charpoly=spectrumPolynomial mu from spec)

end AdjacentChart

/-! ## The reflection test -/

private theorem quadratic_signs {a b c l r e : ℝ} (ha : 0 < a) (hle : l ≤ e)
    (her : e ≤ r) (hz : a*e^2+b*e+c=0) :
    (0 ≤ a*l^2+b*l+c ∨ 0 ≤ a*r^2+b*r+c) ∧
    (a*l^2+b*l+c ≤ 0 ∨ a*r^2+b*r+c ≤ 0 ∨
      (b+2*a*l ≤ 0 ∧ 0 ≤ b+2*a*r ∧ 0 ≤ b^2-4*a*c)) := by
  have factor (x : ℝ) : a*x^2+b*x+c = (x-e)*(a*(x+e)+b) := by linear_combination hz
  have mono := mul_nonneg ha.le (sub_nonneg.mpr (hle.trans her))
  constructor
  · rw [factor l,factor r]
    by_cases hs : a*(l+e)+b ≤ 0
    · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) hs)
    · exact Or.inr (mul_nonneg (sub_nonneg.mpr her) (by linarith))
  · by_cases hl : a*l^2+b*l+c ≤ 0
    · exact Or.inl hl
    by_cases hr : a*r^2+b*r+c ≤ 0
    · exact Or.inr (Or.inl hr)
    rw [factor] at hl hr
    have sl : a*(l+e)+b < 0 := lt_of_not_ge fun h =>
      hl (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) h)
    have sr : 0 < a*(r+e)+b := lt_of_not_ge fun h =>
      hr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr her) h)
    exact Or.inr (Or.inr ⟨by linarith [mul_nonneg ha.le (sub_nonneg.mpr hle)],
      by linarith [mul_nonneg ha.le (sub_nonneg.mpr her)],
      by nlinarith only [sq_nonneg (2*a*e+b),show 4*a*(a*e^2+b*e+c)=0 by rw [hz,mul_zero]]⟩)

/-- Necessity of the eight sign-polynomial decisions at a root of the reflection quadratic. -/
theorem BranchR.SignTest.of_root {rho mu beta q k tau r e : ℝ}
    (hsum : tau = rho+mu+beta-q-k) (hkr : k ≤ rho) (hbeta : tau < beta)
    (hrb : beta < rho) (hk : 0 < k) (hr : 0 ≤ r) (hrt : 2*r ≤ tau)
    (he : 0 ≤ e) (her : e ≤ r) (hy : 0 < BranchR.Y rho mu beta q k tau r+Ar mu q r*e)
    (hf : F rho mu beta q k tau r e=0) : SignTest rho mu beta q k tau r := by
  let y := BranchR.Y rho mu beta q k tau r
  let a := Ar mu q r
  let b := y+a*(tau-4*r-(q-mu))
  let c := F rho mu beta q k tau r 0
  have ha : 0 < a := by dsimp [a,Ar]; linarith
  have eval (x : ℝ) : F rho mu beta q k tau r x = a*x^2+b*x+c := by
    simp [F,a,b,c,y]
  rw [eval] at hf
  change 0 < y+a*e at hy
  change 0 ≤ r ∧ 2*r ≤ tau ∧ 0 ≤ y+a*r ∧ _
  refine ⟨hr,hrt,by linarith [mul_nonneg ha.le (sub_nonneg.mpr her)],?_⟩
  by_cases hy0 : 0 ≤ y
  · left
    obtain ⟨hmax,hmin⟩ := quadratic_signs ha he her hf
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,add_zero] at hmax hmin
    exact ⟨hy0,by rwa [eval r],by rwa [eval r]⟩
  · right
    let l := -y/a
    have hl : l ≤ e := (div_le_iff₀ ha).2 (by linarith)
    have hv := (branchR_zero_coupling rho mu beta q k tau r hsum hkr hbeta hrb hk hr hrt)
    have hpos : 0 < a*l^2+b*l+c := by rw [← eval,hv.1]; exact hv.2
    obtain ⟨_,hmin⟩ := quadratic_signs ha hl her hf
    have eq : 2*a*l = -2*y := by dsimp [l]; field_simp
    rcases hmin.resolve_left (not_le.mpr hpos) with h | ⟨h1,h2,h3⟩
    · exact ⟨lt_of_not_ge hy0,Or.inl ((eval r).symm ▸ h)⟩
    · exact ⟨lt_of_not_ge hy0,Or.inr ⟨by change b-2*y ≤ 0; linarith,h2,h3⟩⟩

private def oddEval (v e x s : ℝ) := (s-v)*(s-e)-x^2
private def evenEval (v e h x y s : ℝ) := (s-h)*oddEval v e x s-2*y^2*(s-v)

/-- The larger root of a coupled symmetric two-by-two block exceeds both diagonal entries. -/
private theorem odd_roots (v e x : ℝ) (hx : 0 < x) :
    ∃ lo hi : ℝ, lo < e ∧ e < hi ∧ v < hi ∧
      ∀ s, oddEval v e x s = (s-lo)*(s-hi) := by
  let D := Real.sqrt ((v-e)^2+4*x^2)
  have hsq : D^2=(v-e)^2+4*x^2 := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ D := Real.sqrt_nonneg _
  have ⟨hl,hr⟩ := abs_lt_of_sq_lt_sq' (a := v-e) (b := D) (by nlinarith [sq_pos_of_pos hx]) hn
  refine ⟨(v+e-D)/2,(v+e+D)/2,by linarith,by linarith,by linarith,?_⟩
  intro s
  unfold oddEval
  linear_combination hsq/4

private theorem reflection_eval {g e h x y z : ℝ} {lam : Spec5}
    (hs : HasSpectrum5 (reflect5 g e h x y z) lam) (s : ℝ) :
    oddEval (g-z) e x s * evenEval (g+z) e h x y s = ∏ i, (s-lam i) := by
  have eq := congrArg (Polynomial.eval s) hs
  rw [reflect5_charpoly_blocks,oddBlock,evenBlock,symmetric2_charpoly,tridiagonal3_charpoly] at eq
  simp only [spectrumPolynomial,eval_prod,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,
    mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at eq
  dsimp [oddEval,evenEval]
  linear_combination eq

private theorem odd_assignment_test {rho mu beta q k tau g e h x y z : ℝ}
    (hg : 0 ≤ g) (he : 0 ≤ e) (hh : 0 ≤ h) (hy : 0 < y)
    (hsum : tau = rho+mu+beta-q-k) (ht : tau=2*g+2*e+h)
    (hkr : k ≤ rho) (hbeta : tau < beta) (hrb : beta < rho) (hk : 0 < k)
    (ho : ∀ s, oddEval (g-z) e x s = (s+q)*(s-mu))
    (hev : ∀ s, evenEval (g+z) e h x y s = (s-rho)*(s-beta)*(s+k)) :
    BranchR.SignTest rho mu beta q k tau (g+e) := by
  have o0 := ho 0
  have o1 := ho 1
  have ev0 := hev 0
  have ev1 := hev 1
  have ev2 := hev (-1)
  simp only [evenEval,oddEval] at o0 o1 ev0 ev1 ev2
  have hz : z = g+e+(q-mu) := by linear_combination o1-o0
  have hxx : x^2 = (mu-e)*(q+e) := by linear_combination -o0 - e*hz
  have sec : (g+z)*e+(g+z)*h+e*h-x^2-2*y^2 = rho*beta-k*(rho+beta) := by
    linear_combination (ev1-ev2)/2
  have det : (g+z)*e*h-(g+z)*2*y^2-h*x^2 = -rho*beta*k := by linear_combination -ev0
  apply BranchR.SignTest.of_root (e := e) hsum hkr hbeta hrb hk (by linarith)
    (by linarith) he (by linarith)
  · have eq : BranchR.Y rho mu beta q k tau (g+e)+BranchR.Ar mu q (g+e)*e=2*y^2 := by
      unfold BranchR.Y BranchR.Ar
      rw [hz,hxx] at sec
      rw [ht] at *
      linear_combination sec
    rw [eq]
    positivity
  · unfold BranchR.F BranchR.Y BranchR.Ar
    rw [hz,hxx] at sec det
    rw [ht] at *
    linear_combination det - (2*g+e+q-mu)*sec

private theorem cancel_odd_pair {g e h x y z lo hi rho beta k : ℝ}
    (hf : ∀ s, (s-lo)*(s-hi)*evenEval (g+z) e h x y s =
      (s-lo)*(s-hi)*((s-rho)*(s-beta)*(s+k))) :
    ∀ s, evenEval (g+z) e h x y s = (s-rho)*(s-beta)*(s+k) := by
  let O : ℝ[X] := (X-C lo)*(X-C hi)
  let P : ℝ[X] := (X-C h)*((X-C (g+z))*(X-C e)-C (x^2))-C (2*y^2)*(X-C (g+z))
  let Q : ℝ[X] := (X-C rho)*(X-C beta)*(X+C k)
  have hp : O*P=O*Q := by
    apply Polynomial.funext
    intro s
    simpa only [O,P,Q,evenEval,oddEval,eval_mul,eval_add,eval_sub,eval_X,eval_C] using hf s
  have hO : O ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  intro s
  simpa only [P,Q,evenEval,oddEval,eval_mul,eval_add,eval_sub,eval_X,eval_C] using
    congrArg (Polynomial.eval s) (mul_left_cancel₀ hO hp)

/-- Section 8. The two odd eigenvalues select one of the four assignments,
including when the two middle positive or the two negative roots coincide. -/
theorem reflection_cycle_implies_branchR {M : Mat} {lam : Spec5}
    (hr : IsReflectCycle5 M) (_hm : IsSymmNonneg5 M) (hs : HasSpectrum5 M lam)
    (ho : IsOrdered5 lam) (hp : PerronCondition lam) (hl : StrictLowTrace lam) :
    BranchRCondition lam := by
  obtain ⟨g,e,h,x,y,z,σ,hg,he,hh,hx,hy,hz,hm⟩ := hr
  have hs' : HasSpectrum5 (reflect5 g e h x y z) lam := by
    rw [← hm]; exact (charpoly_submatrix_equiv M σ).trans hs
  have ht := hs'.trace_eq.symm
  have trace : trace5 lam=2*g+2*e+h := by
    rw [ht]
    simp [Matrix.trace,Matrix.diag,reflect5,cycle5,Fin.sum_univ_succ]
    ring
  obtain ⟨h10,h21,h32,h43⟩ := ho
  obtain ⟨_,hper⟩ := hp
  obtain ⟨ht0,ht2⟩ := hl
  obtain ⟨htop,_,hn3,hn4⟩ := strict_low_trace_signs _ _ _ _ _ _ h10 h21 h32 h43
    (trace5_eq lam) (by linarith) ht2 ht0
  obtain ⟨lo,hi,hlo,hhi,_,ho⟩ := odd_roots (g-z) e x hx
  have root (s : ℝ) (hs0 : s=lo ∨ s=hi) : ∃ i, s=lam i := by
    have eq := reflection_eval hs' s
    rw [ho] at eq
    rcases hs0 with rfl | rfl <;> simp only [sub_self,zero_mul,mul_zero] at eq <;>
      obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp eq.symm <;> exact ⟨i,sub_eq_zero.mp hi⟩
  have top : hi < lam 0 := by
    obtain ⟨l,v,hle,_,hgv,hv⟩ := odd_roots (g+z) e x hx
    have neg : oddEval (g+z) e x hi < 0 := by
      have oh := ho hi
      simp only [sub_self,mul_zero] at oh
      unfold oddEval at *
      nlinarith only [oh,mul_pos hz (sub_pos.mpr hhi)]
    rw [hv] at neg
    have hiv : hi < v := by
      by_contra! hn
      exact neg.not_ge (mul_nonneg (by linarith) (sub_nonneg.mpr hn))
    have evneg : evenEval (g+z) e h x y v < 0 := by
      unfold evenEval
      rw [hv]
      simp only [sub_self,mul_zero,zero_sub,neg_lt_zero]
      exact mul_pos (by positivity) (sub_pos.mpr hgv)
    have prodneg := mul_neg_of_pos_of_neg (mul_pos (by linarith : 0<v-lo) (sub_pos.mpr hiv)) evneg
    rw [← ho,reflection_eval hs'] at prodneg
    by_contra! hn
    apply prodneg.not_ge
    apply Finset.prod_nonneg
    intro i _
    fin_cases i <;> dsimp <;> linarith
  obtain ⟨i,hi'⟩ := root hi (Or.inr rfl)
  obtain ⟨j,lo'⟩ := root lo (Or.inl rfl)
  have hiCases : hi=lam 1 ∨ hi=lam 2 := by fin_cases i <;> dsimp at hi' <;> first | exact Or.inl hi' | exact Or.inr hi' | exfalso; linarith
  have loCases : lo=lam 3 ∨ lo=lam 4 := by fin_cases j <;> dsimp at lo' <;> first | exact Or.inl lo' | exact Or.inr lo' | exfalso; linarith
  have build (mu beta q k : ℝ)
      (hmu : hi=mu) (hq : lo= -q) (hsum : trace5 lam=lam 0+mu+beta-q-k)
      (hkr : k ≤ lam 0) (hb : trace5 lam < beta) (hb' : beta < lam 0) (hk : 0 < k)
      (prod : ∀ s, (∏ i, (s-lam i))=(s-lo)*(s-hi)*((s-lam 0)*(s-beta)*(s+k))) :
      BranchR.SignTest (lam 0) mu beta q k (trace5 lam) (g+e) := by
    apply odd_assignment_test hg he hh hy hsum trace hkr hb hb' hk
    · intro s
      rw [ho,hmu,hq]
      ring
    · apply cancel_odd_pair (lo := lo) (hi := hi)
      intro s
      rw [← ho,reflection_eval hs',prod,ho]
  rcases hiCases with hi1 | hi2 <;> rcases loCases with lo3 | lo4
  all_goals first
    | (refine ⟨false,false,g+e,?_⟩; apply build _ _ _ _ hi1 (by simpa using lo3))
    | (refine ⟨false,true,g+e,?_⟩; apply build _ _ _ _ hi1 (by simpa using lo4))
    | (refine ⟨true,false,g+e,?_⟩; apply build _ _ _ _ hi2 (by simpa using lo3))
    | (refine ⟨true,true,g+e,?_⟩; apply build _ _ _ _ hi2 (by simpa using lo4))
  all_goals first
    | (dsimp; linarith [trace5_eq lam])
    | (intro s; (first | rw [hi1] | rw [hi2]); (first | rw [lo3] | rw [lo4]); simp [Fin.prod_univ_succ]; ring)

/-- Section 6.2 in arbitrary cyclic order. -/
theorem twoadj {d s mu : Spec5} {M Y : Mat} (hM : M=stdCycle5 d s)
    (hs : ∀ n,0<s n) (hd : ∀ n,0≤d n) (adj : TwoAdjDiag d)
    (spec : HasSpectrum5 M mu) (ext : IsExtremeSpectrum5 mu)
    (hn : Y≠0) (hy : IsSymmNonneg5 Y) (hc : M*Y=Y*M) (hp : ∀ i j,M i j*Y i j=0) :
    ReflectRealizes mu := by
  subst M
  obtain ⟨k,support⟩ := adj
  let π := rotation5 k
  let D := d ∘ π
  let S := s ∘ π
  have rot := stdCycle5_rotate d s k
  have h0 : 0<D 0 := (support _).2 (Or.inl (by simp [π,rotation5]))
  have h1 : 0<D 1 := (support _).2 (Or.inr rfl)
  have zero (n : Fin 5) (h0 : n≠0) (h1 : n≠1) : D n=0 := by
    refine le_antisymm (le_of_not_gt ?_) (hd _)
    intro h
    rcases (support _).1 h with h | h
    · exact h0 (π.injective (h.trans (by simp [π,rotation5])))
    · exact h1 (π.injective h)
  refine AdjacentChart.canonical (d := D) (s := S) (Y := Y.submatrix π π) (fun n => hs _) h0 h1
    (zero 2 (by decide) (by decide)) (zero 3 (by decide) (by decide)) (zero 4 (by decide) (by decide))
    ?_ ext (nonzero_permute hn π) ⟨hy.1.submatrix _,fun _ _ => hy.2 _ _⟩ ?_ ?_
  · rw [← rot]; exact (charpoly_submatrix_equiv _ π).trans spec
  · rw [← rot]; exact commute_permute hc π
  · rw [← rot]; exact fun _ _ => hp _ _

private theorem pair_support {d : Spec5}
    (h : (Finset.univ.filter (fun i => 0<d i)).card=2) : TwoAdjDiag d ∨ TwoNonadjDiag d := by
  obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp h
  have pos (n : Fin 5) : 0<d n ↔ n=i ∨ n=j := by
    simpa using (show n ∈ Finset.univ.filter (fun n => 0<d n) ↔ n ∈ ({i,j} : Finset _) by rw [eq])
  by_cases ij : i+1=j
  · exact Or.inl ⟨i,by simpa [ij] using pos⟩
  by_cases ji : j+1=i
  · exact Or.inl ⟨j,fun n => by rw [ji]; exact (pos n).trans or_comm⟩
  exact Or.inr ⟨i,j,ne,ij,ji,pos⟩

/-- An extreme realization on the C pattern passes the reflection test on the
original spectrum or the polynomial test at the given shift. -/
theorem cycle5_extreme_necessity {lam : Spec5} {u : ℝ} {M : Mat}
    (ho : IsOrdered5 lam) (per : PerronCondition lam) (low : StrictLowTrace lam)
    (hu : 0≤u) (hul : u<trace5 lam/5) (ext : IsExtremeSpectrum5 (shiftSpectrum lam u))
    (pattern : ZeroPatternC M) (hm : IsSymmNonneg5 M) (spec : HasSpectrum5 M (shiftSpectrum lam u)) :
    BranchRCondition lam ∨ BranchCCondition lam := by
  classical
  let mu := shiftSpectrum lam u
  have order : IsOrdered5 mu := by
    obtain ⟨a,b,c,d⟩ := ho
    exact ⟨sub_le_sub_right a _,sub_le_sub_right b _,sub_le_sub_right c _,sub_le_sub_right d _⟩
  have tr : trace5 mu=trace5 lam-5*u := trace5_shiftSpectrum lam u
  have small : StrictLowTrace mu := by
    obtain ⟨_,h⟩ := low
    refine ⟨by rw [tr]; linarith,?_⟩
    change trace5 mu < lam 2-u
    rw [tr]; linarith
  have accept (h : ReflectRealizes mu) : BranchRCondition lam := by
    obtain ⟨N,hr,hn,hp⟩ := h.shift_add hu
    exact reflection_cycle_implies_branchR hr hn hp ho per low
  obtain ⟨Y,hn,hy,hc,hp⟩ := complementary_certificate hm (fun h => h.not_extreme hm.1 spec ext)
  obtain hr | many := cycle5_at_most_two_cert_diag pattern hm spec order small ext hn hy hc hp
  · exact Or.inl (accept hr)
  have count := cycle5_positive_diagonal_count hm (spec.trace_eq ▸ small.1) hp many
  obtain ⟨π,d,s,hd,hs,rot⟩ := pattern.exists_stdCycle5 hm.1
  let N := stdCycle5 d s
  change M.submatrix π π=N at rot
  let T := Y.submatrix π π
  have hspec : HasSpectrum5 N mu := by rw [← rot]; exact (charpoly_submatrix_equiv M π).trans spec
  have sym : IsSymmNonneg5 N := stdCycle5_nonneg hd hs
  have hT : IsSymmNonneg5 T := ⟨hy.1.submatrix _,fun _ _ => hy.2 _ _⟩
  have nt : T≠0 := nonzero_permute hn π
  have comm : N*T=T*N := by rw [← rot]; exact commute_permute hc π
  have comp : ∀ i j,N i j*T i j=0 := by rw [← rot]; exact fun _ _ => hp _ _
  have diag (n : Fin 5) : N n n=d n := by fin_cases n <;> rfl
  have card : (Finset.univ.filter (fun i => 0<N i i)).card =
      (Finset.univ.filter (fun i => 0<M i i)).card := by
    rw [← rot]
    apply Finset.card_bij (fun i _ => π i)
    · exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ eq => π.injective eq
    · intro j hj
      exact ⟨π.symm j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        simpa only [Matrix.submatrix_apply,π.apply_symm_apply] using (Finset.mem_filter.mp hj).2⟩,
        π.apply_symm_apply j⟩
  by_cases single : (Finset.univ.filter (fun i => 0<N i i)).card=1
  · exact Or.inl (accept ⟨N,one_diag rfl hs hd single nt hT comm comp,sym,hspec⟩)
  have two : (Finset.univ.filter (fun i => 0<N i i)).card=2 := by omega
  simp only [diag] at two
  obtain adj | nonadj := pair_support two
  · exact Or.inl (accept (twoadj rfl hs hd adj hspec ext nt hT comm comp))
  obtain hr | ⟨j,test⟩ := twononadj rfl hs hd nonadj hspec order small ext nt hT comm comp
  · exact Or.inl (accept ⟨N,hr,sym,hspec⟩)
  · exact Or.inr ⟨u,j,hu,hul,tr ▸ test⟩

end Sniep5
