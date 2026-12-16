import Q484.Height.Bernardi
import Q484.Signed.SigmaUpperLog

namespace Q484.Signed
open Q484.Height Q484.Mixed

theorem cm_log_ratio {G : Type*} [AddCommGroup G] {K : Type} [Field K] [CharZero K]
    (g : Kˣ →* Multiplicative K) (d σ : G → K) (x y : G) (m : ℕ) (hm : 0 < m)
    (dx : d x ≠ 0) (dy : d y ≠ 0) (dp : d (x+y) ≠ 0)
    (sx : σ x ≠ 0) (sy : σ y ≠ 0) (sp : σ (x+y) ≠ 0) :
    (m : K)^2 * heightPolar (fun w => 2 * bernardiUpperLog g (d w / σ w) / (m : K)^2) x y =
      bernardiUpperLog g (d (x+y) * σ x * σ y / (d x * d y * σ (x+y))) := by
  have h := bernardi_pairing (bernardiUpperLog g) (bernardiUpperLog_mul g) d σ
    (fun w => 2 * bernardiUpperLog g (d w / σ w)) (fun _ => 0) x y 0 0
    (bernardiUpperLog g (d (x+y) * σ x * σ y / (d x * d y * σ (x+y))))
    dx dy dp sx sy sp (by simp) (by intros; simp) (by simp)
  simp only [zero_mul, zero_div, sub_zero] at h
  rw [← h]
  have hn : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold heightPolar
  field_simp <;> ring

end Q484.Signed
