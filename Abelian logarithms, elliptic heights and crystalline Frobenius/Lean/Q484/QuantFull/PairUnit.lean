import Q484.QuantFull.PairRing

namespace Q484.QuantTheta
noncomputable section
namespace PairRing
variable {F : Type*} [NormedField F] [IsUltrametricDist F] {ε : ℝ} (hε : 0 ≤ ε)

def diagUnit (a : Fˣ) (ha : ‖(a:F)‖ = 1) : (PairRing F hε)ˣ where
  val := mk hε (a:F) (a:F) ha.le ha.le (by simpa using hε)
  inv := mk hε ((a⁻¹:Fˣ):F) ((a⁻¹:Fˣ):F)
    (by simp [ha]) (by simp [ha]) (by simpa using hε)
  val_inv := by
    apply Subtype.ext
    exact Prod.ext a.val_inv a.val_inv
  inv_val := by
    apply Subtype.ext
    exact Prod.ext a.inv_val a.inv_val

@[simp] theorem fst_diagUnit (a : Fˣ) (ha : ‖(a:F)‖ = 1) :
    fst F hε ↑(diagUnit hε a ha) = (a:F) := rfl
@[simp] theorem snd_diagUnit (a : Fˣ) (ha : ‖(a:F)‖ = 1) :
    snd F hε ↑(diagUnit hε a ha) = (a:F) := rfl

omit [IsUltrametricDist F] in
theorem root_norm (a : Fˣ) {n : ℕ} (hn : 0 < n) (ha : a^n = 1) : ‖(a:F)‖ = 1 := by
  have hp : ‖(a:F)‖ ^ n = 1 := by
    have he : (a:F)^n = 1 := by simpa using congrArg (fun b : Fˣ => (b:F)) ha
    rw [← norm_pow, he, norm_one]
  rcases lt_trichotomy ‖(a:F)‖ 1 with h|h|h
  · exact False.elim ((pow_lt_one₀ (norm_nonneg _) h hn.ne').ne hp)
  · exact h
  · exact False.elim ((one_lt_pow₀ h hn.ne').ne hp.symm)

def rootUnit (a : Fˣ) {n : ℕ} (hn : 0 < n) (ha : a^n = 1) : (PairRing F hε)ˣ :=
  diagUnit hε a (root_norm a hn ha)

@[simp] theorem fst_rootUnit (a : Fˣ) {n : ℕ} (hn : 0 < n) (ha : a^n = 1) :
    fst F hε ↑(rootUnit hε a hn ha) = (a:F) := rfl
@[simp] theorem snd_rootUnit (a : Fˣ) {n : ℕ} (hn : 0 < n) (ha : a^n = 1) :
    snd F hε ↑(rootUnit hε a hn ha) = (a:F) := rfl

end PairRing
end
end Q484.QuantTheta


