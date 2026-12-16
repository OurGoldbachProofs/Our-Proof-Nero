import Q484.Main.Corpet
import Q484.Main.SmallCoordinates

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
attribute [local instance] AbelianVariety.ambientTopology VectorExtension.ambientTopology

variable {I K : Type} [Field K] [Fintype I] {A : AbelianVariety K}
    (L : Type) [NontriviallyNormedField L] [Algebra K L]
    (f : A.variety.left ⟶ space I K)

/-- The estimate on the three affine charts of the graph of addition. -/
def translationCross : Prop :=
  ∀ y₀ : I → L, Normalized ((0 : A.pointsOver L).toMul.left ≫ f) y₀ →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P Y : A.pointsOver L) (x y z : I → L),
      Normalized (P.toMul.left ≫ f) x → Normalized (Y.toMul.left ≫ f) y →
      Normalized ((P+Y).toMul.left ≫ f) z → ∀ δ : ℝ, 0 < δ →
      (∀ k, ‖y k - y₀ k‖ ≤ δ) → ∀ i j, ‖x i * z j - x j * z i‖ ≤ C * δ

theorem translation_near [IsUltrametricDist L] (cross : translationCross L f)
    (i : I) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ Y : A.pointsOver L in 𝓝 0, ∀ (P : A.pointsOver L) (x : I → L),
      Normalized (P.toMul.left ≫ f) x → c ≤ ‖x i‖ →
      ∀ z, Normalized ((P+Y).toMul.left ≫ f) z →
        inChart ((P+Y).toMul.left ≫ f) i ∧ c ≤ ‖z i‖ := by
  obtain ⟨y₀,h₀⟩ := normalized_exists ((0 : A.pointsOver L).toMul.left ≫ f)
  obtain ⟨C,hC,hcross⟩ := cross y₀ h₀
  have cp : 0 < C := zero_lt_one.trans_le hC
  let δ := (c / 2) / C
  have hd : 0 < δ := div_pos (half_pos hc) cp
  have hs : C * δ < c := by
    rw [show C * δ = c / 2 from mul_div_cancel₀ _ cp.ne']
    exact half_lt_self hc
  filter_upwards [normalized_near f (0 : A.pointsOver L) y₀ h₀ δ hd] with Y hy
  obtain ⟨y,hy,hdif⟩ := hy
  intro P x hx hsep z hz
  obtain ⟨j,hj⟩ := hz.unit
  have hu := IsUltrametricDist.norm_add_le_max (x i * z j - x j * z i) (x j * z i)
  rw [sub_add_cancel, hj, mul_one] at hu
  have hlow : c ≤ ‖z i‖ := by
    rcases le_max_iff.mp (hsep.trans hu) with hbad | hgood
    · have hh := hcross P Y x y z hx hy hz δ hd hdif i j
      rw [hj,mul_one] at hh
      exact (hs.not_ge (hbad.trans hh)).elim
    · rw [norm_mul] at hgood
      exact hgood.trans (mul_le_of_le_one_left (norm_nonneg _) (hx.bound j))
  exact ⟨(hz.mem i).mp (norm_pos_iff.mp (hc.trans_le hlow)),hlow⟩

variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CharZero L]
    [CompleteSpace L] [IsAlgClosed L] [IsClosedImmersion f]

theorem torsion_near (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (hf : f ≫ projection I K = A.variety.hom)
    (cross : translationCross L f) (i : I) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : A.pointsOver L in 𝓝 0, ∀ (P : A.pointsOver L) (n : ℕ),
      0 < n → n • P = 0 → inChart (P.toMul.left ≫ f) i →
      inChart ((P+Y).toMul.left ≫ f) i ∧
      ∀ z, Normalized ((P+Y).toMul.left ≫ f) z → c ≤ ‖z i‖ := by
  have := (local_norm p L).1
  obtain ⟨c,hc,hsep⟩ := torsion_separation p L A f cor dense M hf i
  refine ⟨c,hc,?_⟩
  filter_upwards [translation_near L f cross i c hc] with Y hy
  intro P n hn ht hi
  obtain ⟨x,hx⟩ := normalized_exists (P.toMul.left ≫ f)
  have hz := hy P x hx (hsep P n hn ht hi x hx)
  obtain ⟨z,h⟩ := normalized_exists ((P+Y).toMul.left ≫ f)
  exact ⟨(hz z h).1, fun w hw => (hz w hw).2⟩

end
end Q484.Main

