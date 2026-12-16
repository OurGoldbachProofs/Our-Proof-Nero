import Q484.Local.DiscReceivingRows
open CategoryTheory AlgebraicGeometry Q484.Division
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open Q484.Readout Q484.Geometry Q484.Local Q484.Main

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

open Filter
open scoped Fin.CommRing

theorem zeroReceiveRowsTower {K Ω L : Type} [Field K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} (E : VectorExtension V) {n : ℕ}
    (ep : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ) (H : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}
    (rows : receivingRows E ep v C.U C.coord H k m D Q label) :
    ∃ c : ℕ, ∀ᶠ r in atTop, ∀ [NeZero (m r ^ k)] {T : Type} (σ : T → D r →ₐ[K] L),
    let N := m r ^ k
    ∃ (b : T → Fin n → ZMod N) (accept : T → FullGrid (Fin n) N → Prop),
      (∀ q : ℕ, (n+1)*(2*c)*q ≤ N^2 → ∀ w y,
        (Finset.univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ accept w (y + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ w y, accept w y → ∀ j, rowBound E C.U C.coord H
        (receivingPoints E (σ w) (gridBlock 0 (label r) y j))) ∧
      (∀ w x, receivingPoints E (σ w) (gridBlock (Q r) (label r) x none) =
        receivingPoints E (σ w) (gridBlock 0 (label r) (discShear (b w) x) none) +
          ep (((x.1.val : L) / N) • v)) ∧
      ∀ w x, accept w (discShear (b w) x) → ∀ j, rowBound E C.U C.coord H
        (receivingPoints E (σ w) (gridBlock (Q r) (label r) x j)) := by
  obtain ⟨c,hc⟩ := discReceivingRows E ep v C H rows
  refine ⟨c,?_⟩
  filter_upwards [hc] with r hr
  intro _ T σ N
  choose b accept h using fun w => hr (σ w)
  exact ⟨b,accept,fun q hq w => (h w).1 q hq,fun w => (h w).2.2.1,
    fun w => (h w).2.1,fun w => (h w).2.2.2⟩

end Q484.PositiveSection

