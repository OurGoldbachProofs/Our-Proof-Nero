import Q484.Upper.BoxScaleVary
import Q484.Upper.BoxResolution
namespace Q484.General
open Q484.Upper
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout
open Q484.Scales Q484.Criterion Q484.Corners Filter
open scoped Classical
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem resolved_register_data {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (j dim : ℕ)
    (C c z E : ℝ) (hz : 0 ≤ z) (hE : 10 ≤ E) :
    ∀ᶠ i in atTop, ∀ n₀ : ℕ, 0 < n₀ → n₀ ≤ dim →
    let M := seq i
    let R := smoothR M
    let A := auxU j M
    ∀ {K T : Type} [Field K] [NumberField K]
    {β G ι : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    [Group G] [Fintype G] [DecidableEq G] [Fintype ι]
    {k J J₀ d N b : ℕ} [NeZero N]
    (Sg : AddSubgroup (ι → ZMod N))
    (A' : Matrix ι (Fin n₀) ℤ) (enum : Fin b ≃ ι)
    (P₀ : (↥(allSelections (Fin j) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (a₀ : ℝ),
    let d₀ := (Sg ⊔ (ColumnMap N A').range).index
    let D := Fin (Nat.card (Sg ⧸ ((Sg ⊓ (ColumnMap N A').range).comap Sg.subtype)))
    let κ := ↥(allSelections (Fin j) (β × Fin d))
    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let Ξ := T × ((Fin j → ℤ) ⊕ Finset (Fin j))
    let v := fun t y => A' (enum y) t
    let q := sideMultiplier (fun j => ‖v j‖) (deg i) (2*a₀*j) (1/2)
    ∀ (τ : K →+* ℂ) (tol : ℝ) (Z : Ξ → Matrix X X K)
    (hM : 4 ≤ M) (hf : full.card ≤ M)
    (hx : 0 < Fintype.card X) (hX : Fintype.card X ≤ 2^(M^4))
    (res : BoxResolution (k := k) (m := M) (J := J) (J₀ := J₀) (G := G)
      Sg P₀ τ tol Z A' enum (deg i) a₀ C z R)
    (L : ℝ) (hL : Real.exp L ≤ (deg i:ℝ)^(((1/2:ℝ)/4)*(full.card:ℝ))),
    N = M^j →
    (Fintype.card κ : ℝ) ≤ R^c →
    2 ≤ A → full.card ≤ A → 1 + n₀ ≤ A^500 →
    (∀ t, v t ≠ 0) → 0 ≤ 2*a₀ →
    (deg i : ℝ)^((1/2:ℝ) + 2*a₀*j*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤ (d₀ : ℝ) →
    (Fintype.card D : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
    (Fintype.card W : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * R ^ z) →
    (Fintype.card κ : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
    (∀ U : Fin j → ℕ, (∀ t, (U t : ℝ) ≤ (M : ℝ) * (deg i : ℝ)^(2*a₀) * R^C) →
      ((∏ t, U t : ℕ) : ℝ) ≤ (2 : ℝ) ^ (R ^ z)) →
    (N : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
    (full.card : ℝ) ≤ (M : ℝ) * R ^ z →
    ((fullᶜ).card : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
    (k : ℝ) ≤ R ^ z →
    (J : ℝ) ≤ (M : ℝ) * R ^ z →
    let V₀ := A * ((waveIndices (gridY M)).card + 1)
    let I₀ := ↥full → Fin (tileRows d₀ (∏ t, q t))
    let fee := ⌊(Fintype.card X : ℝ) / R^3⌋₊
    ∃ hq₀ : ∀ t, NeZero (N * q t),
    letI := hq₀
    ∃ u : BoxInputs Ξ X D κ W k M J d₀ N full q,
      u.bound ≤ (2:ℝ)^((M:ℝ)^E) ∧
      (∀ l a y w, ‖u.M l a y w‖ ≤ (2:ℝ)^((M:ℝ)*R^(3*z+1))) ∧
      (∀ l, u.cost l ≤ fee) ∧
      2*Real.exp L*(V₀:ℝ)^1000 ≤ Fintype.card I₀ ∧
      (∏ t, q t) * full.card * 2 * V₀^1000 ≤ d₀ ∧
      (∀ t l, boundedLetter M l →
        ∃ P B : Matrix X X ℂ, (Z (t,l)).map τ = u.U₀ (t,l) + P + B ∧
        P.rank ≤ fee ∧ (∀ a b, ‖u.U₀ (t,l) a b‖ ≤ (2:ℝ)^((M:ℝ)*R^(2*(z+1)+1))) ∧
        ∀ a b, ‖B a b‖ ≤ tol + tol) := by
  filter_upwards [boxScaleVary scale j dim (η:=1/2) (by norm_num) C c z hz hE] with i sc
  intro n₀ hn hd M R A K T _ _ β G ι _ _ _ _ _ _ _ k J J₀ d N b _ Sg A' enum P₀ _ _ a₀
  intro d₀ D κ P₁ W₀ W full X Ξ v q τ tol Z hM hf hx hX res L hL
  intro hN hk hA hfu hdim hnz ha₀ hprod hD hW hκ hB hN' hf' hg hk' hJ V₀ I₀ fee
  obtain ⟨q₀,hq₀,u,r,U,V,P,hq,hU,hV,hu,hv,hP,hproper,hscalar,hP',hb,he,ha₁,hb₁,hleft,hsplit,hr⟩ := res
  change q₀ = q at hq
  subst q₀
  letI := hq₀
  have hM₀ : M ≤ M^2 := by nlinarith only [hM]
  obtain ⟨fee',hbound,hmat,hfee,hI,hrow,hfee'⟩ :=
    sc n₀ hn hd _ Ξ X D κ W k M J d₀ N full q u U V (2*a₀) v hU hV hN rfl hu
      hk hv hA hfu hdim hnz ha₀ hprod P hP hproper hscalar hD hW hκ (hB U hu)
      hN' hP' hf' hg hk' hJ hleft hf hM₀ hx hX hb he ha₁ hb₁ L hL
  have hR : 0 < R := smoothR_pos M
  have hcost (a : ℕ) (ha : (a : ℝ) * R^3 ≤ Fintype.card X) : a ≤ fee :=
    Nat.le_floor ((le_div_iff₀ (by positivity : 0 < R^3)).mpr ha)
  refine ⟨hq₀,u,hbound,hmat,fun l => (hfee l).trans (hcost _ hfee'),hI,hrow,?_⟩
  intro t l hl
  have hsplit' : ∃ P B : Matrix X X ℂ, (Z (t,l)).map τ = u.U₀ (t,l) + P + B ∧
        P.rank ≤ r ∧ (∀ a b, ‖u.U₀ (t,l) a b‖ ≤ (2:ℝ)^((M:ℝ)*R^(2*(z+1)+1))) ∧
        ∀ a b, ‖B a b‖ ≤ tol + tol := by
    cases l <;> exact hsplit t _ hl
  obtain ⟨P',B',heq,hp,hu',hb'⟩ := hsplit'
  exact ⟨P',B',heq,hp.trans (hcost _ hr),hu',hb'⟩
end Q484.General



