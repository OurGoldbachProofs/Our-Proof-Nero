import Mathlib
open MeasureTheory Set
open scoped ENNReal
namespace SymHolder
private theorem liftCircle (x : AddCircle (1:ℝ)) :
    ∃ a : ℝ, (a : AddCircle (1:ℝ)) = x ∧ |a| = ‖x‖ := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨a - round a,?_,?_⟩
  · rw [QuotientAddGroup.mk_sub]
    simp
  · simp [AddCircle.norm_eq]

private theorem circle_le (a : ℝ) : ‖(a : AddCircle (1:ℝ))‖ ≤ |a| := by
  simpa [AddCircle.norm_eq] using round_le a 0

private theorem bin {r : ℝ} (hr : 0 < r) {a : ℝ} (h : |a| < 4*r) :
    ∃ i : Fin 8, (i.val : ℝ) * r ≤ a+4*r ∧ a+4*r < (i.val + 1 : ℝ)*r := by
  have b := abs_lt.mp h
  have t : 0 ≤ (a + 4*r)/r := div_nonneg (by linarith) hr.le
  refine ⟨⟨⌊(a+4*r)/r⌋₊,Nat.floor_lt t |>.mpr ?_⟩,?_,?_⟩
  · rw [div_lt_iff₀ hr]; norm_num; linarith
  · exact (le_div_iff₀ hr).mp (Nat.floor_le t)
  · exact (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
variable {K : Type*} {m : ℕ}
theorem partition (π : K → (Fin m → AddCircle (1:ℝ))) (x : K) {r : ℝ} (hr : 0 < r) :
    ∃ f : ↥{y | dist (π y) (π x) < 4*r} → (Fin m → Fin 8),
      ∀ y z, f y = f z → dist (π y.val) (π z.val) < r := by
  classical
  let B : Set K := {y | dist (π y) (π x) < 4*r}
  choose a ha eq using fun (y : B) i => liftCircle (π y.val i - π x i)
  have bound : ∀ (y : B) i, |a y i| < 4*r := by
    intro y i
    rw [eq, ← dist_eq_norm]
    exact (dist_pi_lt_iff (by positivity : 0 < 4*r)).mp y.property i
  choose f hf hg using fun y i => bin hr (bound y i)
  refine ⟨f,fun y z e => (dist_pi_lt_iff hr).mpr fun i => ?_⟩
  have h := hf y i
  have g := hg y i
  rw [e] at h g
  rw [dist_eq_norm, ← sub_sub_sub_cancel_right (π y.val i) (π z.val i) (π x i),
    ← ha, ← ha, ← QuotientAddGroup.mk_sub]
  exact lt_of_le_of_lt (circle_le _) (abs_lt.mpr (by constructor <;> linarith [hf z i,hg z i]))

variable [AddCommGroup K] [MeasurableSpace K] [MeasurableAdd K]
theorem doubling (μ : Measure K) [μ.IsAddLeftInvariant]
    (π : K →+ (Fin m → AddCircle (1:ℝ))) (x : K) {r : ℝ} (hr : 0 < r) :
    μ {y | dist (π y) (π x) < 4*r} ≤ (8:ℝ≥0∞)^m * μ {y | dist (π y) (π x) < r} := by
  classical
  obtain ⟨f,hf⟩ := partition π x hr
  let A := fun i => Subtype.val '' {y | f y = i}
  have bound : ∀ i, μ (A i) ≤ μ {y | dist (π y) (π x) < r} := by
    intro i
    by_cases e : (A i).Nonempty
    · obtain ⟨_,z,hz,rfl⟩ := e
      rw [← measure_preimage_add μ (x-z.val) {y | dist (π y) (π x) < r}]
      apply measure_mono
      rintro _ ⟨y,hy,rfl⟩
      change dist (π (x-z.val+y.val)) (π x) < r
      rw [map_add,map_sub,show π x - π z.val + π y.val = π y.val - π z.val + π x by abel,
        dist_eq_norm,add_sub_cancel_right,← dist_eq_norm]
      exact hf y z (Eq.trans hy (Eq.symm hz))
    · simp [Set.not_nonempty_iff_eq_empty.mp e]
  calc
    _ ≤ μ (⋃ i, A i) := measure_mono fun y hy =>
      mem_iUnion.mpr ⟨f ⟨y,hy⟩,⟨⟨y,hy⟩,rfl,rfl⟩⟩
    _ ≤ ∑ i, μ (A i) := measure_iUnion_fintype_le μ A
    _ ≤ ∑ _i : Fin m → Fin 8, μ {y | dist (π y) (π x) < r} :=
      Finset.sum_le_sum fun i _ => bound i
    _ = _ := by simp [nsmul_eq_mul]
#print axioms doubling
end SymHolder
