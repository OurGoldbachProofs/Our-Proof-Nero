import Q484.Scales.WordCap
import Q484.Scales.WordPaths
import Q484.Scales.WordShift
import Q484.Scales.WordEnd

namespace Q484.Scales

set_option maxHeartbeats 1200000 in
theorem word_budget {x y z cost op disc W B α bound : ℝ}
    {m dim core n t M U T w r d a b p : ℕ} (bits : ℕ)
    (hm : 10 ≤ m) (hx : 4 ≤ x) (hxs : x ≤ (m:ℝ)^2) (hy : x ≤ y)
    (hz : z ≤ (m:ℝ)^4) (hdz : 4*y*((d+1:ℕ):ℝ) ≤ z) (hcz : cost ≤ z)
    (hcost : 40*x*((n+1:ℕ):ℝ)*((t+1:ℕ):ℝ) ≤ cost)
    (hop : 0 ≤ op) (hW : 0 ≤ W) (hB : 0 ≤ B) (hα : 0 ≤ α) (hb₀ : 0 ≤ bound)
    (hdim : (dim:ℝ) ≤ 2^x) (hcore : (core:ℝ) ≤ 2^x) (hn : ((n+1:ℕ):ℝ) ≤ 2^x)
    (ht : (t:ℝ) ≤ 2^x) (hM : (M:ℝ) ≤ x) (hu : (U:ℝ) ≤ x) (hT : (T:ℝ) ≤ x)
    (hw : (w:ℝ) ≤ 2^x) (hr : (r:ℝ) ≤ 2^x) (hd : (d:ℝ) ≤ 2^x)
    (ha : (a:ℝ) ≤ 2^x) (hb : (b:ℝ) ≤ 2^x) (hp : (p:ℝ) ≤ 2^x)
    (ho : op ≤ 2^x) (hg : disc ≤ x) (hw' : W ≤ 2^y) (hb' : B ≤ 2^y)
    (ha' : α ≤ (2:ℝ)^(-3*z)) (hbound : bound ≤ (2:ℝ)^((m:ℝ)^10)) :
    let err := (2:ℝ)^(-z)
    let scaleBound := 3 * (2:ℝ)^disc
    let part := (w:ℝ) * ((1 + 2 / (2:ℝ)^bits) * op) +
      (r:ℝ) * (1 + 2 / (2:ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2:ℝ)^bits)
    let cap := scaleBound * ((dim:ℝ)^(n+1) * (2^M + 2 / (2:ℝ)^bits)^2 * part^n)
    let shift := (w:ℝ) * ((1 + 2 / (2:ℝ)^bits) * ((d:ℝ) * ((dim:ℝ) * W)^d * α))
    let R := part + shift + scaleBound * (2^M + 2 / (2:ℝ)^bits) + (2^M + 2 / (2:ℝ)^bits)
    let coreBound := (w:ℝ) * ((1 + 2 / (2:ℝ)^bits) * ((core:ℝ) * B)^d)
    (a:ℝ)*(Real.sqrt (p:ℝ)*cap^t) ≤ (2:ℝ)^cost ∧
    (b:ℝ)*(Real.sqrt (p:ℝ)*((t:ℝ)*err*(cap+1)^t)) ≤ (2:ℝ)^(-z + 2*cost) ∧
    ((dim:ℝ)*bound+1)^2*R+coreBound ≤ (2:ℝ)^((m:ℝ)^11) ∧
    (dim:ℝ)*R*((dim:ℝ)^n*((n+1:ℕ):ℝ)*R^n)*shift ≤ err := by
  intro err scaleBound part cap shift R coreBound
  obtain ⟨hc,hcap⟩ := word_cap (bits := bits) (n := n) hx hop hdim hM hw hr hu hT ho hg
  obtain ⟨hbad,hgood⟩ := word_paths hx hc hcap ha hb hp ht
    (show 0 ≤ err by unfold err; positivity) (show err ≤ (2:ℝ)^(-z) from le_rfl) hcost
  obtain ⟨hpart,hscale,hlast⟩ := word_partial (bits := bits) hx hop hdim hM hw hr hu hT ho hg
  obtain ⟨hs,hs',hcore'⟩ := word_shift (bits := bits) hx hy hW hB hα hdim hcore hw hd
    hw' hb' ha' hdz
  have hx₀ : 0 ≤ x := by linarith
  have hzt : 40*x*((n+1:ℕ):ℝ) ≤ z :=
    (le_mul_of_one_le_right (by positivity : 0 ≤ 40*x*((n+1:ℕ):ℝ))
      (show (1:ℝ) ≤ ((t+1:ℕ):ℝ) by push_cast; linarith [Nat.cast_nonneg (α := ℝ) t])).trans
        (hcost.trans hcz)
  have hz₀ : 0 ≤ z := (by positivity : 0 ≤ 40*x*((n+1:ℕ):ℝ)).trans hzt
  have hsp : shift ≤ (2:ℝ)^(10*x) := hs'.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hR : 0 ≤ R := by
    have hpo : 0 ≤ part := by unfold part; positivity
    have hso : 0 ≤ scaleBound := by unfold scaleBound; positivity
    change 0 ≤ shift at hs
    unfold R
    positivity
  have hR' : R ≤ (2:ℝ)^(12*x) := by
    refine (add_le_add (add_le_add (add_le_add hpart hsp) hscale) hlast).trans ?_
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 10*x+2 ≤ 12*x by linarith))
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_two]
    exact le_of_eq (by ring)
  exact ⟨hbad,hgood,word_end hm hx hxs hR hR'
    (hcore'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hdz.trans hz)))
    hs hs' hb₀ hbound hdim hn hzt⟩

end Q484.Scales
