import Q484.ExtensionsFull.Dimensions

namespace Q484.ExtensionsFull
open Q484.Upper Q484.MovingCompare
open Q484.Main Q484.Scales Q484.Criterion Q484.Smooth Q484.Corners Q484.Readout Q484.Stopping Q484.Compression Q484.Tensor Real Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

theorem scaleShape {seq deg : ℕ → ℕ} (h : PaperScale seq deg) (η : ℝ) (hη : 0 < η)
    {k n d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (e : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n)) :
    ∀ᶠ i in atTop,
      let M := seq i
      let N := M^k
      let β := Fin ⌈X M^3⌉₊
      let slots := k*(⌈X M^3⌉₊*d)
      let stage := auxU k M
      let y := gridY M
      let V₀ := stage*((waveIndices y).card+1)
      let J₀ := M*⌈smoothR M⌉₊^(k+65)
      let P₂ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
      let full := collapsedFull P₂ (Fin k → β)
      let total := d^k*full.card
      let G := Multiplicative (FullGrid (Fin n) N)
      ∀ [NeZero N] [Nonempty β]
        (S₀ : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N)), S₀.index = M →
        (Fin slots ≃ Fin k × β × Fin d) →
      let P₀ := allowedLabels β (S₀.map (targetEquiv N (targetWord k e)).toAddMonoidHom : Set ((Fin k → Fin d) → ZMod N))
      let W₀ := (Fin k × β → JetIndex d J₀)
      let X₀ := Subtype P₀ × ((RetainedBox full M (jetOrder M) × (Fin k × β → G)) × W₀)
      let Y := JetIndex (fullᶜ).card (jetOrder M) × (((P₂ → ZMod N) × W₀) × (Fin slots → Fin N))
      let H := Fintype.card Y
      let T := log (Fintype.card (sliceData H total N (gridS k M))) + log H + 1 + 7*log 2 + 600*log stage
      let r := ⌈exp T⌉₊
      let a := uniformActive (N^total) r V₀
      0 < Fintype.card X₀ ∧ Fintype.card X₀ ≤ 2^(stage/2) ∧
      0 < r ∧ k*(3*2^k) ≤ stage ∧ (r:ℝ) ≤ 2*exp T ∧
      exp T ≤ (deg i:ℝ)^((η/4)*full.card) ∧ r*V₀^1000 ≤ N^total ∧
      Fintype.card X₀ = N^total*H ∧ a*r*H ≤ 2^stage ∧
      (((waveIndices y).card*(k*(3*2^k))*(8*stage^500) : ℕ):ℝ) ≤ smoothR M^3 ∧
      PhysicalWordDimensions X₀ Y total N (gridS k M) stage y := by
  let c := k*(Fintype.card (Fin d)+1)^k + (2*d)*k + k*k*Fintype.card (Fin d)
  have hb : 0 < d^k := pow_pos hd _
  filter_upwards [boxDimensions h hk hd e, boxPhysicalCosts h hk hd e,
    target_register_size_generic h hk e, physical_jet_budget h (d := d) (c := c) (Fin d) hk le_rfl,
    capacity_mult h hk hb c (lt_min hη zero_lt_one) (min_le_right _ _),
    h.D_top.eventually (eventually_ge_atTop 1)] with i dims costs size budget cap hD
  intro M N β slots stage y V₀ J₀ P₂ full total G nz nb S₀ hs idx P₀ W₀ X₀ Y H T r a
  obtain ⟨hx,hx₀⟩ := size S₀
  obtain ⟨hr,hn,hrT,_,hvol,hcard,hsize,hscale⟩ := costs S₀ hs idx hx hx₀
  have hdim : PhysicalWordDimensions X₀ Y total N (gridS k M) stage y := (dims S₀ hs idx).1
  refine ⟨hx,hx₀,hr,hn,hrT,?_,hvol,hcard,hsize,hscale,hdim⟩
  have hpos : 0 < N^total * H := hx.trans_eq hcard
  have hH : 0 < H := Nat.pos_of_ne_zero fun hh => by
    rw [hh, mul_zero] at hpos
    exact lt_irrefl _ hpos
  let D := Fintype.card (sliceData H total N (gridS k M))
  have hd' : 0 < D := Fintype.card_pos_iff.mpr hdim.1
  let B := ⌈(X M)^3⌉₊
  let W₃ := (P₂ → ZMod N) × W₀
  let W₂ := (P₂ → ZMod N) × (W₀ × (Fin (slots-k) → Fin N))
  have hB : 0 < B := by simpa only [Fintype.card_fin] using (Fintype.card_pos (α := Fin B))
  have hslots : k ≤ slots := Nat.le_mul_of_pos_right _ (Nat.mul_pos hB hd)
  have hw : Fintype.card W₃ * N^slots = Fintype.card W₂ * N^k :=
    orbit_register_width hslots N (P₂ → ZMod N) W₀
  have hw₀ : Fintype.card W₃ * N^(k*(B*Fintype.card (Fin d))) = Fintype.card W₂ * N^k := by
    rw [Fintype.card_fin]
    exact hw
  obtain ⟨hf,ht,hW⟩ := budget (W₂ := W₂) (W₃ := W₃) rfl hw₀
  change full.card = B^k at hf
  have ht₀ : (fullᶜ).card ≤ c*((1+B)^k-full.card) := by
    simpa only [Finset.card_compl] using ht
  change Fintype.card W₂ ≤ M^(c*((1+B)^k-full.card)) at hW
  simp only [hf] at ht₀ hW
  have htotal : total = d^k*B^k := congrArg (fun n => d^k*n) hf
  have data : Fin D ≃ sliceData H (d^k*B^k) N (gridS k M) := by
    rw [← htotal]
    exact (Fintype.equivFin _).symm
  have index : ((Fin k → Fin N) × (W₂ × JetIndex (fullᶜ).card (jetOrder M))) ≃ Fin H := by
    refine Fintype.equivFinOfCardEq ?_
    change _ = Fintype.card (JetIndex (fullᶜ).card (jetOrder M) × (W₃ × (Fin slots → Fin N)))
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hw]
    ring
  have hT := (cap index ht₀ hW hH data hd').1
  rw [hf]
  refine hT.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hD) ?_)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) (by positivity)

end Q484.ExtensionsFull

