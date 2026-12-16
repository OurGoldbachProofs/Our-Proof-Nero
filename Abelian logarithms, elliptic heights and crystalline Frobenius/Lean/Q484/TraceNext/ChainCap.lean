import Q484.ExtensionsFull.Trace
import Q484.TraceFull.RawModel

namespace Q484.TraceNext
open Q484.ExtensionsFull Q484.TraceFull

theorem raw_cap_mono {H m N s A I C r : ℕ} {B Y err : ℝ}
    {sample : SliceArray H m N s ℂ} (hb : B ≤ Y)
    (h : RawModel (Fin C) (Fin I) H m N s A r B err sample) :
    RawModel (Fin C) (Fin I) H m N s A r Y err sample := by
  obtain ⟨blocks,change,right,left,model,hblocks,hrank,hchange,hr,hl,he,hmodel⟩ := h
  exact ⟨blocks,change,right,left,model,
    fun j b k x y => (hblocks j b k x y).trans hb, hrank,
    fun j b x y => (hchange j b x y).trans hb, fun x y => (hr x y).trans hb,
    fun x y => (hl x y).trans hb, he, hmodel⟩

theorem cap10 (m : ℕ) (hm : 10 ≤ m) : ((2:ℝ)^(m^10))^10 ≤ (2:ℝ)^(m^11) := by
  rw [← pow_mul, pow_succ m 10]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hm)

end Q484.TraceNext
