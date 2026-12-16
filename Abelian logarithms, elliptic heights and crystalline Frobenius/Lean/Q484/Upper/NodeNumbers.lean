import Q484.Scales.UpperCombined

namespace Q484.Upper
open Filter Q484.Scales
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def nodeZ (U : ℕ) : ℝ := 4 * (U : ℝ)^102
def nodeTol (U : ℕ) : ℝ := (2:ℝ)^(-((U:ℝ)^350))
def nodeBits (U q : ℕ) : ℕ := q / (4 * U^102)

structure NodeParameters (U t m D : ℕ) (a W qExp pExp : ℝ) : Prop where
  hD : 0 < nodeZ U
  hbig : (nodeBits U (upperQ qExp m D) : ℝ) * nodeZ U ≤ upperQ qExp m D
  hb : 0 < (nodeBits U (upperQ qExp m D) : ℝ)
  hq : 0 < upperQ qExp m D
  ht : (U : ℝ)^100 ≤ t
  hu : 8 ≤ (U : ℝ)
  hP : 0 ≤ precision pExp m D
  htol : nodeTol U < 1
  hsmall : (3 / Real.log 2) * nodeTol U + (nodeZ U)⁻¹ < 1
  hfinal : ∀ z : ℝ, z ≤ (U:ℝ)^102 →
    ((3 / Real.log 2) * nodeTol U + (nodeZ U)⁻¹) * z ≤ 1
  herror : ∀ N V B ε roundErr : ℝ,
    0 ≤ N → 0 ≤ V → 0 ≤ B → 0 ≤ ε → N ≤ (2:ℝ)^W → V ≤ (2:ℝ)^((U:ℝ)+1) →
    B ≤ (2:ℝ)^W → ε ≤ (2:ℝ)^((U:ℝ) - (U:ℝ)^400) →
    roundErr ≤ (2:ℝ)^(-((U:ℝ)^380)) →
    (t:ℝ) * V^(t-1) * ε + N * ((2:ℝ)^(-(upperQ qExp m D:ℝ)) * B^t +
      (2:ℝ)^(precision pExp m D/3) * ((t:ℝ) * B^(t-1) * (2:ℝ)^(-precision pExp m D))) +
        roundErr ≤ nodeTol U
  hnorm : ∀ n bits : ℕ, ∀ fieldCost discCost J normG : ℝ,
    fieldCost ≤ W → discCost ≤ W → (n:ℝ) ≤ U →
    (bits:ℝ) ≤ W → J ≤ W * Real.log 2 →
    normG = 2 * ((bits : ℝ) * Real.log 2) + (n : ℝ) * (2 * ((bits : ℝ) * Real.log 2) + J) →
    fieldCost + discCost + upperQ qExp m D + t * (normG / Real.log 2) + upperQ qExp m D ≤
      (D:ℝ)^(-a) * 2 * (precision pExp m D/3)

abbrev NodeNumbers (U t m D : ℕ) (a W : ℝ) (qExp : ℝ := a) (pExp : ℝ := a) : Prop :=
  NodeParameters U t m D a W qExp pExp

theorem node_numbers {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ i in atTop, NodeNumbers (auxU k (m i)) ((auxU k (m i))^100)
      (m i) (D i) a ((m i:ℝ) * smoothR (m i)^C) := by
  filter_upwards [h.upper_combined hk ha C, h.upper_envelope hk ha C,
    h.m_top.eventually (eventually_gt_atTop 0),
    h.D_top.eventually (eventually_gt_atTop 0)] with i hc he hm hd
  obtain ⟨hp, hn, herr, hf⟩ := hc
  obtain ⟨hu, h12, hz, _⟩ := he
  let U := auxU k (m i)
  let q := upperQ a (m i) (D i)
  have h8 : 8 ≤ (U:ℝ) := hu
  have hu0 : 0 < U := by exact_mod_cast (show (0:ℝ) < U by linarith)
  have hzq : 4 * U^102 ≤ q := by
    have hm1 : (1:ℝ) ≤ m i := by exact_mod_cast (show 1 ≤ m i from hm)
    have hz' : 4 * (U:ℝ)^102 ≤ (q:ℝ) :=
      hz.trans ((le_mul_of_one_le_left (by linarith only [h12]) hm1).trans
        (upperQ_bounds hm hd h12).1)
    exact_mod_cast hz'
  have hz0 : 0 < 4 * U^102 := by positivity
  have ht : ((U^100 : ℕ) : ℝ) = (U:ℝ)^100 := Nat.cast_pow _ _
  have htol := hf (nodeZ U) 0 le_rfl (by positivity)
  refine ⟨?_, ?_, ?_, hz0.trans_le hzq, ht.ge, hu, ?_, htol.1, htol.2.1,
    fun z hz' => (hf (nodeZ U) z le_rfl hz').2.2, ?_, ?_⟩
  · unfold nodeZ
    change 0 < 4 * (U:ℝ)^102
    positivity
  · unfold nodeZ nodeBits
    exact_mod_cast Nat.div_mul_le_self q (4 * U^102)
  · unfold nodeBits
    exact_mod_cast Nat.div_pos hzq hz0
  · exact le_trans (by positivity) hp
  · intro N V B ε re hN hV hB hε hn' hv' hb' he' hr
    exact herr _ N V B ε re hN hV hB hε hn' hv' hb' ht.le he' hr
  · intro n bits fc dc J G hf' hd' hn' hb hj hg
    exact hn _ n bits fc dc J G hf' hd' ht.le hn' hb hj hg

end
end Q484.Upper
