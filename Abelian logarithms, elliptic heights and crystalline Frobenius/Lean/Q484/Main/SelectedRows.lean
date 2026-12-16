import Q484.Main.SelectedSeparation
import Q484.AddChange.Torsion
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


/-- A common chart bound for actual rows over every extension of the receiving place. -/
def rowBound (V : E.total.left.Opens) {J : Type} (X : J → Γ(E.total.left,V))
    (H : ℝ) (y : E.ambientPoints L) : Prop :=
  ∃ h : y.toMul.left (⊥ : PrimeSpectrum L) ∈ V, ∀ j, ‖ambientEval V y.toMul h (X j)‖ ≤ H

theorem discarded_fraction {N C g : ℕ} [NeZero N] (hg : 0 < g) (hd : d = 2*g)
    (B : Finset (Fin d → ZMod N)) (h : B.card ≤ 2 * (C * N ^ (2*(g-1)))) :
    B.card * N^2 ≤ 2*C * Nat.card (Fin d → ZMod N) := by
  have hcard : Nat.card (Fin d → ZMod N) = N ^ d := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  rw [hcard]
  calc
    _ ≤ 2 * (C * N ^ (2*(g-1))) * N^2 := Nat.mul_le_mul_right _ h
    _ = 2*C * N ^ d := by
      rw [← mul_assoc, mul_assoc (2*C), ← pow_add, show 2*(g-1)+2 = d by omega]

theorem selected_rows [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (fw : geometricIntersectionInput K L) (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i))
    (g : ℕ) (hg : 0 < g) (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    (hd : d = 2*g) (hM : A.MilneFiniteFlat) (hp : p.Prime)
    (P : E.points) (v : Fin d → L) (exp : (Fin d → L) → E.ambientPoints L)
    (hs : ∀ N : ℕ, ¬ p ∣ N →
        N • exp ((N : L)⁻¹ • v) = restrictPoints E.total (fieldPointArrow K L) P ∧
        ∀ j : ℕ, exp (((j : L) / (N : L)) • v) = j • exp ((N : L)⁻¹ • v))
    (c : ℝ) (good : ∀ (N : ℕ), 0 < N → ¬ p ∣ N →
        ∀ (T : E.ambientPoints L), N • T = 0 →
          inChart ((projectAmbient E L T).toMul.left ≫ f) i →
          separatedAt E f i c T ∧ ∀ j : ℕ,
            separatedAt E f i c (T + exp (((j : L) / (N : L)) • v)))
    (V : E.total.left.Opens) {J : Type} (X : J → Γ(E.total.left,V)) (H : ℝ)
    (h0 : exp 0 = 0)
    (bound : ∀ (N : ℕ), 0 < N → ¬ p ∣ N → ∀ (T : E.ambientPoints L), N • T = 0 →
          inChart ((projectAmbient E L T).toMul.left ≫ f) i →
          ∀ t : L, ‖t‖ ≤ 1 → rowBound E V X H (T + exp (t • v)))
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
        B.card * (m r ^ k)^2 ≤ 2*C * Nat.card (Fin d → ZMod (m r ^ k)) ∧
        ∀ x ∉ B, rowBound E V X H (receivingPoints E σ (label r x)) ∧
          rowBound E V X H (receivingPoints E σ (label r (x + j • b))) ∧
          rowBound E V X H (receivingPoints E σ (j • Q r + label r x)) := by
  obtain ⟨C,hC⟩ := selected_separation E f fw i hn g hg hdim hM hp P v exp hs c good
    m hm D hfield Q label data
  refine ⟨C,?_⟩
  filter_upwards [hm,hC] with r hr hc
  intro σ
  have : NeZero (m r ^ k) := ⟨hr.1.ne'⟩
  obtain ⟨b,hb,split,hB⟩ := hc σ
  refine ⟨b,hb,split,?_⟩
  have prime : ¬ p ∣ m r ^ k := fun h => hr.2 (hp.dvd_of_dvd_pow h)
  have ht (x : Fin d → ZMod (m r ^ k)) :
      m r ^ k • receivingPoints E σ (label r x) = 0 := by
    rw [← map_nsmul, kummer_label_torsion, map_zero]
  intro j
  obtain ⟨B,hcard,keep⟩ := hB j
  refine ⟨B,discarded_fraction hg hd B hcard,?_⟩
  intro x hx
  obtain ⟨u,w,_⟩ := keep x hx
  have a := bound _ hr.1 prime _ (ht x) u.1 0 (by simp)
  have z := bound _ hr.1 prime _ (ht (x + j • b)) w.1
  have a' := z 0 (by simp)
  rw [zero_smul,h0,add_zero] at a a'
  refine ⟨a,a',?_⟩
  rw [split]
  apply z
  have hu : ‖((m r ^ k : ℕ) : L)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L) (m r ^ k), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr prime)
  rw [norm_div,hu,div_one]
  exact (local_norm p L).2.2.2 j

end Q484.Main

