import Q484.Stopping.JetBudget
import Q484.Stopping.JetRows
import Q484.Stopping.TargetRegisterDimensions

namespace Q484.Stopping
open Q484.FourierCut Q484.Main Q484.Smooth Q484.Corners Q484.Compression Q484.Scales Q484.Readout Q484.MovingCompare Filter
open scoped Classical Fin.CommRing
set_option synthInstance.maxSize 8192
set_option Elab.async false
set_option synthInstance.maxHeartbeats 40000
set_option maxHeartbeats 650000
set_option pp.maxSteps 200
set_option maxRecDepth 8192

theorem jet_dimensions {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let B := ⌈X m^3⌉₊
    let β := Fin B
    let N := m^k
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    let r := k*(B*d)
    let a := d^k * B^k
    let J := m * ⌈smoothR m⌉₊^(k+65)
    let L := jetOrder m
    let G := Multiplicative (FullGrid (Fin n) N)
    let e := targetWord k (flattenShift n)
    let P₂ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₂ (Fin k → β)
    let W₀ := Fin k × β → JetIndex d J
    let W := (P₂ → ZMod N) × (W₀ × (Fin (r-k) → Fin N))
    let Y := JetIndex (fullᶜ).card L × (((P₂ → ZMod N) × W₀) × (Fin r → Fin N))
    ∀ [NeZero N],
    let H := Fintype.card Y
    ∀ (idx : Fin r ≃ Fin k × β × Fin d)
      (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N)), S.index = m →
    let P₀ := allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))
    let I := Subtype P₀ × ((RetainedBox full m L × (Fin k × β → G)) × W₀)
    ∃ (_row : ((P₂ → ZMod N) × (Fin k × β → JetIndex d J × G)) ×
        JetIndex (fullᶜ).card L ≃ Fin H)
      (_col : (Fin k → Fin N) × (W × JetIndex (fullᶜ).card L) ≃ Fin H),
    Fintype.card (Fin k → Letter (Fin n)) = d^k ∧
    k * Fintype.card (Fin k → Letter (Fin n)) ≤ jetConstant k d ∧
    full.card = B^k ∧ (fullᶜ).card ≤ (1+B)^k ∧
    Fintype.card W ≤ m^(jetConstant k d * (1+B)^k) ∧ 0 < H ∧
    0 < Fintype.card I ∧ Fintype.card I ≤ 2^(auxU k m/2) ∧
    Fintype.card I = H*N^a ∧ H*N^a ≤ 2^(auxU k m/2) := by
  filter_upwards [jet_budget scale hk (Fintype.card (Fin 1 × Letter (Fin n))) Fintype.card_pos,
    target_register_dimensions scale hk n, scale.m_top.eventually (eventually_ge_atTop 1)]
    with i jets dims hm
  intro m B β N d r a J L G e P₂ full W₀ W Y nz H idx S hi P₀ I
  obtain ⟨hkr,hf,hr,hw⟩ := @jets nz
  have hpos : 0 < m := hm
  have hR := smoothR_pos m
  have hJ : 0 < J := Nat.mul_pos hpos (pow_pos (Nat.ceil_pos.mpr hR) _)
  have hL : 0 < L := Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast hpos) (pow_pos hR 40))
  have eq : G ≃ (Fin d → ZMod N) :=
    (shiftQ (flattenShift n) N).toEquiv.trans Multiplicative.ofAdd.symm
  obtain ⟨hH,⟨row⟩,⟨col⟩⟩ := jet_rows (N := N) (β := β) (G := G)
    idx hkr eq P₂ (JetIndex (fullᶜ).card L) J hJ
    (orbit_jet_nonempty _ hL)
  have hη : Fintype.card (Fin k → Letter (Fin n)) = d^k := by
    simp only [d, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, one_mul]
  have hkη : k * Fintype.card (Fin k → Letter (Fin n)) ≤ jetConstant k d := by
    rw [hη]
    exact Nat.le_add_left _ _
  have ha : a = d^k * full.card := congrArg (d^k * ·) hf.symm
  have bounds := dims S row hi ha
  exact ⟨row,col,hη,hkη,hf,hr,hw,hH,bounds⟩
end Q484.Stopping
#print axioms Q484.Stopping.jet_dimensions
