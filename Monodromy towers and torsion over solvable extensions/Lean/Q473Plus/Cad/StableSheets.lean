import Q473Plus.Cad.KernelNormal
import Q473Plus.Cad.StageIndex
import Q473Plus.Cad.RetainedKernel
import Q473Plus.Cad.Kernel
open NormedSpace
open Set Filter LieAlgebra
namespace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {G A L V : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [LieRing L] [LieAlgebra ℚ L] [IsSemisimple ℚ L]
  [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A]
  [LieRing V] [LieAlgebra ℚ_[p] V] [IsSemisimple ℚ_[p] V] [Module.Finite ℚ_[p] V]

theorem stable_sheets (ρ : G →* Aˣ) (he : Topology.IsEmbedding (fun g => (ρ g : A)))
    (hr : 0 < (expSeries ℚ_[p] A).radius)
    (H : Subgroup G) (T : ℕ → Subgroup G) (op : ∀ j, IsOpen (T j : Set G))
    (anti : Antitone T) (eq : (⋂ j, (T j : Set G)) = (H : Set G))
    (u : V →ₗ[ℚ_[p]] A) (br : ∀ x y, u ⁅x,y⁆ = u x * u y - u y * u x)
    (range : LinearMap.range u = curveSpace ℚ_[p] ρ ⊤)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (span : Submodule.span ℚ_[p] (Set.range f) = curveSpace ℚ_[p] ρ ⊤)
    (growth : Tendsto (fun j => (T j).index) atTop atTop)
    (dense : Dense {g : G | ∃ a : L ≃ₗ⁅ℚ⁆ L, ∀ x, f (a x) = adjointMatrix ρ g (f x)}) :
    ∀ᶠ b in atTop,
      Tendsto (fun n => ((T (b+n)).comap (T b).subtype).index) atTop atTop ∧
      (∀ g : T b, ∀ Y ∈ tangentCore ℚ_[p] (ρ.comp (T b).subtype) (H.comap (T b).subtype),
        adjointMatrix (ρ.comp (T b).subtype) g Y ∈
          tangentCore ℚ_[p] (ρ.comp (T b).subtype) (H.comap (T b).subtype)) ∧
      ∀ n (g : T b), g.val ∈ retainedKernel ρ f (rationalCore p ρ H f hbr span) →
        ∀ q : T b ⧸ (T (b+n)).comap (T b).subtype, g • q = q := by
  filter_upwards [stage_core ρ he.continuous H T op anti eq u br range f hbr span,
    kernel_stabilizes ρ he hr H T op anti eq u br range f hbr span] with b st ker
  refine ⟨tail_index T anti growth b,st.2,?_⟩
  let D := rationalCore p ρ H f hbr span
  let N := (retainedKernel ρ f D).comap (T b).subtype
  have stable := st.2
  rw [restrict_core _ ρ (T b) (op b)] at stable
  have localDense : Dense {g : T b | ∃ a : L ≃ₗ⁅ℚ⁆ L, ∀ x, f (a x) = adjointMatrix ρ g.val (f x)} := by
    apply (dense_iff_inter_open).mpr
    intro W ho hn
    have hopen := (op b).isOpenMap_subtype_val W ho
    obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := dense.inter_open_nonempty _ hopen (hn.image Subtype.val)
    exact ⟨x,hx,h⟩
  haveI : N.Normal := kernel_normal ρ he.continuous H (T b) f D
    (rationalCore_mem ρ H f hbr span) (fun g hg => stable ⟨g,hg⟩) localDense
  intro n g hg q
  have le : N ≤ (T (b+n)).comap (T b).subtype := by
    intro x hx
    have hm : x.val ∈ (H : Set G) := ker x.val hx x.property
    rw [← eq] at hm
    exact mem_iInter.mp hm (b+n)
  exact normal_fixes_sheets le hg q
end Q473Plus.Cad
