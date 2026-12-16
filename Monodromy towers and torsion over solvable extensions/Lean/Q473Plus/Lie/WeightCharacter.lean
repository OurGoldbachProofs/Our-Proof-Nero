import Q473Plus.Lie.WeightDegree
import Q473Plus.Lie.PowerFixed

namespace Q473Plus.Lie
open Matrix

theorem weight_character {p d : ℕ} [Fact p.Prime] (W : Subgroup (Mat d p)ˣ)
    (x : Fin d → AlgebraicClosure ℚ_[p]) (hx : x ≠ 0)
    (he : ∀ g ∈ W, ∃ z : AlgebraicClosure ℚ_[p], (g : Mat d p).map
      ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x) :
    ∃ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]), FiniteDimensional ℚ_[p] L ∧
      Module.finrank ℚ_[p] L ≤ d ∧ ∃ w : Fin d → L, w ≠ 0 ∧ ∀ g : W, ∃ c : L,
        (g.val : Mat d p).map ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ w = c • w := by
  let j := (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])
  let B : W → Matrix (Fin d) (Fin d) (AlgebraicClosure ℚ_[p]) :=
    fun g => j.mapMatrix (g.val : Mat d p)
  choose z hz using (show ∀ g : W, ∃ z : AlgebraicClosure ℚ_[p], B g *ᵥ x = z • x from
    fun g => he g.val g.property)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  have cancel {a b : AlgebraicClosure ℚ_[p]} (e : a • x = b • x) : a = b :=
    mul_right_cancel₀ hi (congrFun e i)
  have h1 : B 1 = 1 := map_one j.mapMatrix
  have hm (g h : W) : B (g*h) = B g * B h :=
    map_mul j.mapMatrix (g.val : Mat d p) (h.val : Mat d p)
  let χ : W →* AlgebraicClosure ℚ_[p] :=
    { toFun := z
      map_one' := by
        apply cancel
        rw [← hz,h1,one_mulVec,one_smul]
      map_mul' := by
        intro g h
        apply cancel
        rw [← hz,hm,← mulVec_mulVec,hz h,mulVec_smul,hz g,smul_smul,mul_comm (z h)] }
  let A : W → Matrix (Fin d) (Fin d) ℚ_[p] :=
    fun g => (g.val : Mat d p).map (algebraMap ℤ_[p] ℚ_[p])
  obtain ⟨L,hL,hd,w,hw,hwg⟩ := weight_degree A χ x hx hz
  exact ⟨L,hL,hd,w,hw,hwg⟩

end Q473Plus.Lie
