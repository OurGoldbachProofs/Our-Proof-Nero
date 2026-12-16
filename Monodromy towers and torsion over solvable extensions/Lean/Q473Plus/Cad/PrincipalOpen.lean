import Q473Plus.Cad.ConcreteTower
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {R X : Type*} [CommRing R] [Nontrivial R]
  {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]
  (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])) [CompactSpace G]

open Q473Plus.Exact.Words Matrix
theorem principal_open_images [Countable R] (domain : IsDomain R)
    (D : Subgroup G) (hd : IsClosed (D : Set G))
    (L : X → Subgroup G) (hc : ∀ x, IsClosed (L x : Set G))
    (hs : ∀ x (g : G), ∃ y ∈ L x, y⁻¹ * g ∈ D)
    (lang : Uniform) (t : Set k) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    (base : X → R →+* k)
    (cover : ∀ T : ℕ → Subgroup G, Antitone T →
      (∀ j, IsClosed (T j : Set G)) → (∀ j, (T j).FiniteIndex) →
      (∀ j, ∀ g : G, ∃ y ∈ T j, y⁻¹ * g ∈ D) →
      Tendsto (fun j => ((T j).comap D.subtype).index) atTop atTop →
      ∃ (j N σ : ℕ) (Y : Set (Fin N → k)) (S : Type) (_ : CommRing S)
        (_ : IsDomain S) (_ : Algebra R S) (_ : Module.Finite R S)
        (q : MvPolynomial (Fin N) k →+* S) (ev : (Fin N → k) → S →+* k),
        N ≤ σ ∧ Module.rank (IntermediateField.adjoin ℚ t) K ≤ σ ∧
        CutOutInWeight σ Y ∧ (∃ e, Dominates e Y) ∧
        (∀ y ∈ Y, ∀ P, ev y (q P) = eval y P) ∧
        ∀ x, L x ≤ T j → ∃ y ∈ points (K : Set k) Y,
          ∀ r, ev y (algebraMap R S r) = base x r) :

    ∃ r : R, r ≠ 0 ∧ ∃ n : ℕ, (∀ x, base x r ≠ 0 → IsOpen (L x : Set G) ∧ (L x).index ≤ n) ∧
      (L '' {x | base x r ≠ 0}).Finite := by
  classical
  letI : IsDomain R := domain
  letI : Nonempty {r : R // r ≠ 0} := ⟨⟨1,one_ne_zero⟩⟩
  obtain ⟨f,sur⟩ := exists_surjective_nat {r : R // r ≠ 0}
  let r := fun n : ℕ => ∏ j ∈ Finset.range n, (f j).val
  let Z := fun n : ℕ => {x | base x (r n) = 0}
  have mem (x : X) (n : ℕ) : x ∈ Z n ↔ ∃ j < n, base x (f j).val = 0 := by
    simp [Z,r,map_prod,Finset.prod_eq_zero_iff]
  have hz : Monotone Z := by
    intro i j hij x hx
    obtain ⟨m,hm,e⟩ := (mem x i).mp hx
    exact (mem x j).mpr ⟨m,hm.trans_le hij,e⟩
  have hzr : ∀ b : R, b ≠ 0 → ∃ n, ∀ x, base x b = 0 → x ∈ Z n := by
    intro b hb
    obtain ⟨j,hj⟩ := sur ⟨b,hb⟩
    exact ⟨j+1,fun x hx => (mem x _).mpr ⟨j,lt_add_one _,by rw [hj]; exact hx⟩⟩
  obtain ⟨n,h,fin⟩ := concrete_tower_lang G D hd L hc hs Z hz lang t ht K base hzr cover
  exact ⟨r n,Finset.prod_ne_zero_iff.mpr (fun j _ => (f j).property),n,h,fin⟩
end Q473Plus.Cad
