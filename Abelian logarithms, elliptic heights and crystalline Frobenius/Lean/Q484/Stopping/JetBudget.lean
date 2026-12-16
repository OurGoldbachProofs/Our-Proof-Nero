import Q484.Upper.ResolvedJet
import Q484.Stopping.JetRemainder
import Q484.MovingCompare.OrbitRegisterCard

namespace Q484.Stopping
open Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Q484.MovingCompare Filter
open scoped Classical
set_option maxHeartbeats 650000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

def jetConstant (k d : ℕ) := k*(d+1)^k + 2*d*k + k*k*d + k*d^k

private theorem jet_compl_card {α : Type} [Fintype α] [inst : DecidableEq α]
    {s : Finset α} {b : ℕ} (h : (sᶜ).card ≤ b) :
    Fintype.card α - s.card ≤ b := by
  rwa [Finset.card_compl] at h

theorem jet_budget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) (d : ℕ) (hd : 0 < d) :
    ∀ᶠ i in atTop,
    let m := seq i
    let B := ⌈X m^3⌉₊
    let N := m^k
    let J := m * ⌈smoothR m⌉₊^(k+65)
    let r := k*(B*d)
    let P₂ := ↥((fullSelectionIndices (Fin k) (Fin B × Fin d))ᶜ)
    let full := collapsedFull P₂ (Fin k → Fin B)
    let W := (P₂ → ZMod N) × ((Fin k × Fin B → JetIndex d J) × (Fin (r-k) → Fin N))
    ∀ [NeZero N],
    k ≤ r ∧ full.card = B^k ∧ (fullᶜ).card ≤ (1+B)^k ∧
      Fintype.card W ≤ m^(jetConstant k d * (1+B)^k) := by
  let c := jetConstant k d
  have hc : k*(Fintype.card (Fin d)+1)^k + 2*d*k + k*k*Fintype.card (Fin d) ≤ c := by
    rw [Fintype.card_fin]
    exact Nat.le_add_right _ _
  have ht : Tendsto (fun i => Real.log (seq i : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp scale.m_top)
  filter_upwards [resolvedJet scale hk hc, scale.m_top.eventually (eventually_ge_atTop 1),
      ht.eventually (eventually_ge_atTop (((c*k+1:ℕ):ℝ) * Real.log 2))] with i jets hm hx
  intro m B N J r P₂ full W nz
  have hx' : ((c*k+1:ℕ):ℝ) ≤ X m :=
    (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hx
  have h1 : (1:ℝ) ≤ X m := le_trans (by exact_mod_cast (show 1 ≤ c*k+1 from Nat.succ_pos _)) hx'
  have hB : c*k+1 ≤ B := by
    have hp : X m ≤ X m ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ h1 (show (1:ℕ) ≤ 3 by decide)
    have hu := (hx'.trans hp).trans (Nat.le_ceil (X m ^ 3))
    exact_mod_cast hu
  have hkr : k ≤ r := Nat.le_mul_of_pos_right _ (Nat.mul_pos ((Nat.succ_pos _).trans_le hB) hd)
  have he := orbit_register_width hkr N (P₂ → ZMod N) (Fin k × Fin B → JetIndex d J)
  have hdim : k*(B*Fintype.card (Fin d)) = r := congrArg (fun x => k*(B*x)) (Fintype.card_fin d)
  have width := (congrArg (fun x => Fintype.card ((P₂ → ZMod N) × (Fin k × Fin B → JetIndex d J)) * N^x) hdim).trans he
  obtain ⟨hf,hr,hw⟩ := jets (W₂ := W) width
  change full.card = B^k at hf
  have sub : c*((1+B)^k-full.card) ≤ (1+B)^k := by
    rw [hf]
    exact jet_remainder c k B ((Nat.le_succ _).trans (hB.trans (Nat.le_add_left _ _)))
  have hwbig : m^(c*((1+B)^k-full.card)) ≤ m^(c*(1+B)^k) :=
    Nat.pow_le_pow_right hm (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  refine ⟨hkr,hf,?_,hw.trans hwbig⟩
  rw [Finset.card_compl]
  exact (jet_compl_card (α := P₂ ⊕ (Fin k → Fin B))
    (s := full) (inst := fun a b => Classical.propDecidable (a = b)) hr).trans sub

end Q484.Stopping
#print axioms Q484.Stopping.jet_budget



