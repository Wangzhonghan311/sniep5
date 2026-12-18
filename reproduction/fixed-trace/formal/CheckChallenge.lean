module
public import Challenge
public import Persistent.Main
public section

namespace Test5
theorem criterion_iff (l : Spec) (ho : Ordered l) : Realizable l ↔ criterion l :=
  Persistent.criterion_iff l ho
theorem reflection16 (U b c d : ℝ) (hu : 2 < U) (he : U=c+d-b+1) :
    (candidates U b c d).Finite ∧ (candidates U b c d).ncard ≤ 16 :=
  Persistent.reflection16 U b c d hu he

theorem pair45 (r a b c d : ℝ) (hu : 2 < r+a) :
    {x : ℝ × ℝ | pair r a b c d x.1 x.2}.Finite ∧
    {x : ℝ × ℝ | pair r a b c d x.1 x.2}.ncard ≤ 45 :=
  Persistent.pair45 r a b c d hu

theorem sniep5 : target := ⟨criterion_iff, reflection16, pair45⟩
end Test5
