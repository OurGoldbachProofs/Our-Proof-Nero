import Q484.Upper.NodeNumbers
import Q484.Quant.ChangedCost

namespace Q484.Quant
open Q484.Upper Filter

open Q484.Scales


set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
abbrev ChangedNumbers (U t m D : ℕ) (a α W : ℝ) : Prop :=
  NodeNumbers U t m D a W α ((a+α)/2)

theorem changed_numbers {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    {a α : ℝ} (hα : 0 < α) (hs : α ≤ a) (C : ℝ) :
    ∀ᶠ i in atTop, ChangedNumbers (auxU k (m i)) ((auxU k (m i))^100)
      (m i) (D i) a α ((m i:ℝ) * smoothR (m i)^C) := by
  filter_upwards [node_numbers h hk hα C, changed_precision_profile h hk hα hs C] with i old hp
  obtain ⟨hn,he⟩ := hp.control ((auxU k (m i))^100) (Nat.cast_pow _ _).le
  refine ⟨old.hD,old.hbig,old.hb,old.hq,old.ht,old.hu,hp.hP,old.htol,old.hsmall,
    old.hfinal,he,?_⟩
  intro n bits fc dc J G hf hd hn' hb hj hg
  exact hn n bits fc dc G J hn' hb hj hg hf hd
end Q484.Quant
