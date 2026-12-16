import Q484.Local.TranslationFiber
import Q484.Local.TowerNorm
import Q484.Local.JointFiniteExact

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Main
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.Local
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem receivingAcceptance {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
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
    (rows : receivingRows E e v C.U C.coord B k m D Q label) :
    ∃ c e₀ : ℕ, B ≤ (p : ℝ)^e₀ ∧ ∀ᶠ r in atTop,
      let N := m r ^ k
      ∀ [NeZero N] [NumberField (D r)] [FiniteDimensional K (D r)],
      ∃ accept : ↥(receivingPlaces (D r) place) → FullGrid (Fin n) N → Prop,
      (∀ q : ℕ, (n+1)*(2*c)*q ≤ N^2 → ∀ w x,
        (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ accept w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ w x, accept w x → chartKeep C (Q r) (label r) x) ∧
      ∀ w x, accept w x → ∀ (hx : chartKeep C (Q r) (label r) x) j t,
        ‖algebraMap (D r) (receiveField (D r) p place ((receivingIndex (D r) place).symm w))
          (sectionValue C.U (C.coord t) (gridBlock (Q r) (label r) x j).toMul.left (hx j))‖ ≤
            (p : ℝ)^e₀ := by
  obtain ⟨c,h⟩ := rows
  obtain ⟨e₀,he⟩ := pow_unbounded_of_one_lt B
    (show (1 : ℝ) < p by exact_mod_cast (Fact.out : p.Prime).one_lt)
  refine ⟨c,e₀,he.le,?_⟩
  filter_upwards [h] with r hr
  intro N _ _ _
  obtain ⟨σ,_,hσ⟩ := placeEmbedding K (D r) L p hn place heq
  let emb := fun w => σ ((receivingIndex (D r) place).symm w)
  choose b _perm _split slices using fun w => hr (emb w)
  choose bad hbad bounds using fun w (a : Fin N) => slices w a.val
  let accept := fun w (x : FullGrid (Fin n) N) => ∀ j, gridLabel x j ∉ bad w x.1
  refine ⟨accept,?_,?_⟩
  · intro q hq w x
    refine le_trans ?_ (translationFiber (bad w) (2*c) q (hbad w) hq x)
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro a ha
    simp only [mem_filter] at ha ⊢
    exact ha
  have hgrid (w) (x : FullGrid (Fin n) N) (keep : accept w x) : ∀ j, rowBound E C.U C.coord B
      (receivingPoints E (emb w) (gridBlock (Q r) (label r) x j)) := by
    rintro (_ | i)
    · exact (bounds w x.1 x.2.1 (keep none)).2.2
    · exact (bounds w x.1 (x.2.2 i) (keep (some i))).1
  constructor
  · intro w x keep
    exact (grid_sections C (emb w) (Q r) (label r) x (hgrid w x keep)).choose
  intro w x keep hx j t
  obtain ⟨_,hv⟩ := grid_sections C (emb w) (Q r) (label r) x (hgrid w x keep)
  rw [← hσ]
  exact (hv j t).trans he.le

end Q484.Local
