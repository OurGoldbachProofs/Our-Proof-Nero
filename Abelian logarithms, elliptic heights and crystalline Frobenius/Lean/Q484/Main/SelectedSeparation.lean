import Q484.Main.SelectedReceiving
import Q484.Main.ReceivingCount

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.Main
open Q484.Geometry Q484.Division Q484.Readout Q484.Projection.ProjectiveChart Q484.Local
variable {K Ω L : Type} [Field K] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K Ω]
    [Algebra K L] [Algebra Ω L] [IsScalarTower K Ω L]
    {A : AbelianVariety K} (E : VectorExtension A) {d p k : ℕ}
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
variable [NumberField K] [CompleteSpace L] [IsAlgClosed L] {I : Type} [Fintype I]

/-- At the selected levels the p-adic split holds for all prolongations
and rows at once. Neither the analytic radius nor the mark depends on r. -/
theorem selected_separation (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (fw : geometricIntersectionInput K L) (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i))
    (g : ℕ) (hg : 0 < g) (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    (hM : A.MilneFiniteFlat) (hp : p.Prime)
    (P : E.points) (v : Fin d → L) (exp : (Fin d → L) → E.ambientPoints L)
    (hs : ∀ N : ℕ, ¬ p ∣ N →
        N • exp ((N : L)⁻¹ • v) = restrictPoints E.total (fieldPointArrow K L) P ∧
        ∀ j : ℕ, exp (((j : L) / (N : L)) • v) = j • exp ((N : L)⁻¹ • v))
    (c : ℝ) (good : ∀ (N : ℕ), 0 < N → ¬ p ∣ N →
        ∀ (T : E.ambientPoints L), N • T = 0 →
          inChart ((projectAmbient E L T).toMul.left ≫ f) i →
          separatedAt E f i c T ∧ ∀ j : ℕ,
            separatedAt E f i c (T + exp (((j : L) / (N : L)) • v)))
    (m : ℕ → ℕ) (hm : ∀ᶠ r in atTop, 0 < m r ^ k ∧ ¬ p ∣ m r)
    (D : ℕ → IntermediateField K Ω)
    (hfield : ∀ᶠ r in atTop, ∃ Q : fieldRows E.total Ω,
        m r ^ k • Q = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        D r = levelField (m r ^ k) Q ∧
        (D r).fixingSubgroup = divStabilizer K Ω (m r ^ k) Q)
    (Q : ∀ r, fieldRows E.total (D r))
    (label : ∀ r, (Fin d → ZMod (m r ^ k)) →+ fieldRows E.total (D r))
    (data : ∀ᶠ r in atTop,
        m r ^ k • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y) :
    ∃ C : ℕ, ∀ᶠ r in atTop, ∀ σ : D r →ₐ[K] L,
    ∃ b : Fin d → ZMod (m r ^ k),
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
        receivingPoints E σ (label r (x + j • b)) + exp (((j : L) / ((m r ^ k : ℕ) : L)) • v)) ∧
      ∀ j : ℕ, ∃ B : Finset (Fin d → ZMod (m r ^ k)),
        B.card ≤ 2 * (C * (m r ^ k)^(2*(g-1))) ∧
        ∀ x ∉ B, separatedAt E f i c (receivingPoints E σ (label r x)) ∧
          separatedAt E f i c (receivingPoints E σ (label r (x + j • b))) ∧
          separatedAt E f i c (receivingPoints E σ (j • Q r + label r x)) := by
  classical
  obtain ⟨C,hC⟩ := receiving_count (L := L) E f fw i hn g hg hdim
  refine ⟨C,?_⟩
  filter_upwards [hm,data,selected_receiving E hM hp P v exp hs m hm D hfield Q label data]
    with r hr hd hspl
  intro σ
  haveI : NeZero (m r ^ k) := ⟨hr.1.ne'⟩
  obtain ⟨b,hb,hsplit,_⟩ := hspl σ
  refine ⟨b,hb,hsplit,?_⟩
  have prime : ¬ p ∣ m r ^ k := fun h => hr.2 (hp.dvd_of_dvd_pow h)
  have h := hC (m r ^ k) c v exp σ (Q r) (label r) b hd.2.1 (good _ hr.1 prime) hsplit
  intro j
  obtain ⟨B,hB,hzero⟩ := h 0
  obtain ⟨D',hD,hj⟩ := h j
  refine ⟨B ∪ D', ?_, ?_⟩
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hB hD)
  intro x hx
  have hx' := not_or.mp (mt Finset.mem_union.mpr hx)
  exact ⟨by simpa only [zero_smul, add_zero] using (hzero x hx'.1).1, hj x hx'.2⟩

end Q484.Main

