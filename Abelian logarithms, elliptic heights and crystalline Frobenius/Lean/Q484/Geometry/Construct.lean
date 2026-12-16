import Q484.Geometry.Shrink
import Q484.Geometry.Rescale
import Q484.Geometry.AddLimit
import Q484.Geometry.Log
import Q484.Geometry.Limit

namespace Q484.Geometry
open Filter Topology

variable {G K V : Type*} [AddCommGroup G] [NontriviallyNormedField K]
  [CharZero K] [NormedAddCommGroup V] [NormedSpace K V] [CompleteSpace V]
  [IsUltrametricDist V]

theorem construct_log (t : G → V) (U : AddSubgroup G) (p : ℕ) (C : ℝ)
    (hp : 0 < p) (hc : ‖(p : K)‖ < 1) (hC : 0 ≤ C)
    (herr : ∀ y ∈ U, ‖t (p • y) - (p : K) • t y‖ ≤ C * ‖t y‖ ^ 2)
    (hsmall : ∀ y ∈ U, C * ‖t y‖ ≤ ‖(p : K)‖)
    (hadd : ∀ x ∈ U, ∀ y ∈ U,
      ‖t (x+y) - (t x + t y)‖ ≤ C * (max ‖t x‖ ‖t y‖)^2)
    (cover : ∀ x : G, ∃ n : ℕ, 0 < n ∧ n • x ∈ U) :
    ∃ f : G →+ V, (∀ x, ParameterLimit (K := K) p t x (f x)) ∧
      ∀ x ∈ U, ‖f x - t x‖ ≤ C * ‖t x‖^2 / ‖(p : K)‖ := by
  letI : Module ℚ V := Module.compHom V (algebraMap ℚ K)
  have hne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have shrink := shrink_pow t U p C herr hsmall
  have hseq (x : U) := rescale_limit (p : K) (norm_pos_iff.mpr hne) hc
    (fun k => t ((p^k) • (x : G))) C ‖t x‖ hC (shrink _ x.property) (by
      intro n
      rw [pow_succ' p, mul_smul]
      exact herr _ (U.nsmul_mem x.property _))
  choose l hl hclose using hseq
  have hsum (x y : U) : l (x+y) = l x + l y := by
    refine add_limit_of_quadratic (C := C) (r := max ‖t x‖ ‖t y‖)
      hne hc ?_ (hl x) (hl y) (hl (x+y))
    intro k
    change ‖t ((p^k) • ((x : G) + y)) - _‖ ≤ _
    rw [smul_add]
    refine (hadd _ (U.nsmul_mem x.property _) _ (U.nsmul_mem y.property _)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC
    apply pow_le_pow_left₀ (by positivity)
    exact max_le ((shrink _ x.property k).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
      ((shrink _ y.property k).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
  let L : U →+ V := {
    toFun := l
    map_add' := hsum
    map_zero' := by
      have h := hsum 0 0
      rw [zero_add] at h
      exact (add_left_cancel (show l 0 + 0 = l 0 + l 0 by simpa only [add_zero] using h)).symm }
  refine ⟨globalLog U L cover, ?_, ?_⟩
  · intro x
    obtain ⟨n, hn, hu⟩ := cover x
    refine ⟨n, hn, ?_⟩
    intro m _
    have hmem : (m*n) • x ∈ U := by rw [mul_smul]; exact U.nsmul_mem hu m
    rw [← map_nsmul]
    have he : globalLog U L cover ((m*n) • x) = l ⟨_, hmem⟩ :=
      globalLog_apply_subgroup U L cover ⟨_, hmem⟩
    rw [he]
    exact hl ⟨_, hmem⟩
  · intro x hx
    have he : globalLog U L cover x = l ⟨x, hx⟩ := globalLog_apply_subgroup U L cover ⟨x, hx⟩
    rw [he]
    simpa using hclose ⟨x, hx⟩

end Q484.Geometry

