import Q473Plus.DivisionLayers
import Q473Plus.PrimaryTower

namespace Q473Plus.Elliptic.Theta
open Q473Plus.Exact Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem first_torsion {X : Type*} [AddCommGroup X] (x : X) (hx : x ≠ 0)
    (n : ℕ) (hn : p^n • x = 0) : ∃ y : X, y ≠ 0 ∧ p • y = 0 := by
  induction n with
  | zero => exact (hx (by simpa using hn)).elim
  | succ n ih =>
    by_cases h : p^n • x = 0
    · exact ih h
    · exact ⟨_,h,by rw [← mul_smul,← pow_succ']; exact hn⟩

theorem residual_vector (A : AbelianVariety K)
    (E : LayerCoordinates p (Fin 2) A.Points) (j : ℕ) [Finite (PrimaryTower A p j)]
    (hne : PrimaryTower A p j ≠ ⊥) :
    ∃ v ∈ matrixFixed (LayerCoordinates.representation (Gal K) E).range 1 j, v ≠ 0 := by
  have h : ∃ x : PrimaryTower A p j, x ≠ 0 := by
    by_contra! hz
    apply hne
    apply bot_unique
    intro x hx
    exact AddSubgroup.mem_bot.mpr (congrArg Subtype.val (hz ⟨x,hx⟩))
  obtain ⟨x,hx⟩ := h
  obtain ⟨n,_,hn⟩ := primaryExponent A p j
  obtain ⟨y,hy,kill⟩ := first_torsion (p := p) x hx n
    (Subtype.ext (Subtype.ext (Subtype.ext (hn x))))
  let z : killedBy A.Points p 1 :=
    ⟨y.val.val.val,by
      change p^1 • y.val.val.val = 0
      rw [pow_one]
      exact congrArg (fun t : PrimaryTower A p j => t.val.val.val) kill⟩
  let e := divisionToMatrix A E 1 (by decide)
  refine ⟨e.equiv z,(e.layer j z).mpr y.property,?_⟩
  intro hz
  have he := e.equiv.injective (hz.trans (map_zero e.equiv).symm)
  have e0 : y.val.val.val = 0 := congrArg (fun t : killedBy A.Points p 1 => t.val) he
  exact hy (Subtype.ext (Subtype.ext (Subtype.ext e0)))

end Q473Plus.Elliptic.Theta
