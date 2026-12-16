import Q484.Main.SimultaneousArchRate
import Q484.Main.SimultaneousGrid
import Q484.PositiveSection.LetterGoodArchPower


open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.Main
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open Q484.Scales

open Q484.Projection.ProjectiveChart Q484.PositiveSection

/-- Uniformly in the layer, the incidence bound and every tested
embedding, with independent sets of exceptional shifts. -/
theorem simultaneous_places {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [NontriviallyNormedField L] [Algebra K L] [IsAlgClosed L] [IsUltrametricDist L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (e : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J) (B : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}
    (p : ℕ) [Fact p.Prime] (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (rows : receivingRows E e v C.U C.coord B k m D Q label)
    (P : E.points) (params : E.parameters (Fin n)) (hc : E.goodParameters params)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    {Idx : Type} [Fintype Idx] (f : A.variety.left ⟶ space Idx K) (i : Idx)
    (hi : f ⁻¹ᵁ U K i ≠ ⊥) (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    (hpos : 0 < n) (hk : 0 < k) (g : ℕ) (hm : Tendsto m atTop atTop)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (size : ∀ᶠ r in atTop, Module.finrank K (D r) ≤ (m r ^ k)^(n^2+n+1)) :
    ∃ c e₀ height : ℕ, Fintype.card (Option (Fin n)) * g ≤ c ∧
    ∀ Cinc : ℕ, ∀ᶠ r in atTop,
      let N := m r ^ k
      let s := ⌈smoothR (m r)^31⌉₊^2
      ∀ [NeZero N] [NumberField (D r)],
      N • Q r = restrictPoints E.total (fieldPointArrow K (D r)) P →
      Function.Injective (label r) →
      ∃ (q : ℕ) (accept : ↥(receivingPlaces (D r) place) → FullGrid (Fin n) N → Prop)
        (arch : InfinitePlace (D r) → FullGrid (Fin n) N → Prop),
      0 < q ∧ c ≤ s ∧ 3 * (s.choose (g+1) * (Fintype.card (Option (Fin n))*Cinc)) < N^2 ∧
      3 * (s*s) < Fintype.card (Option (Fin n) → Fin n → ZMod N) ∧
      3 * ((((receivingPlaces (D r) place).card + Fintype.card (InfinitePlace (D r))) *
        Fintype.card (FullGrid (Fin n) N)) * s.choose c) < q^c ∧
      (∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ accept w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ arch w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ w x, arch w x → rowHeight C (Q r) (label r) x w.embedding ≤ (N:ℝ)^height) ∧
      ∀ w x, accept w x → ∀ (hx : chartKeep C (Q r) (label r) x) j t,
        ‖algebraMap (D r) (receiveField (D r) p place ((receivingIndex (D r) place).symm w))
          (sectionValue C.U (C.coord t) (gridBlock (Q r) (label r) x j).toMul.left (hx j))‖ ≤
            (p : ℝ)^e₀ := by
  obtain ⟨B₀,e₀,_,recv⟩ := receivingAcceptance E e v C B p hn place heq rows
  obtain ⟨ε,height,hε,arch⟩ := letterGoodArchPower C P params hc bost f i hi hC hpos
  obtain ⟨δ,hδ,hδ',rate⟩ := simultaneous_arch_rate hε n
  obtain ⟨c,hc',grid⟩ := simultaneous_grid place n g hk hδ hδ'
  have top : Tendsto (fun r => m r ^ k) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_self_pow hk.ne' (m r)) hm
  refine ⟨c,e₀,height,hc',?_⟩
  intro Cinc
  filter_upwards [hm.eventually (grid Cinc B₀), top.eventually rate,
    top.eventually arch, recv, size] with r hgrid hr ha hrecv hsize
  intro N s _ _ hQ hinj
  obtain ⟨hq,hc₁,hinc,hrep,hfin,ht⟩ := hgrid
  obtain ⟨accept,hcount,_,bound⟩ := hrecv
  obtain ⟨keep,hkeep,hheight⟩ := ha (Q r) (label r) hQ hinj hr
  refine ⟨_,accept,keep,hq,hc₁,hinc,hrep.trans_le ?_,ht hsize,hcount _ hfin,hkeep,hheight,bound⟩
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_option, Fintype.card_fin]
  exact (Nat.le_self_pow hpos.ne' N).trans (Nat.le_self_pow (by omega : n+1 ≠ 0) _)

end Q484.Main
