import Q484.Rank.StructuralBase
import Q484.Rank.StructuralFields
import Q484.Rank.Analytic
import Q484.Rank.ClosedImage
import Q484.Rank.OpenLattice
import Q484.Rank.AnalyticImage

namespace Q484.Rank
open MvPolynomial
noncomputable section

variable {E ρ J σ : Type*} [Field E] [CharZero E] [Fintype ρ] [Fintype J] [Fintype σ]

theorem rational_structuralRank_specialization {F : Type*} [Field F] [CharZero F]
    [Algebra F E] (Y : Matrix ρ J F) (T : σ → ρ × J → ℚ) (x : σ → E)
    (hx : AlgebraicIndependent ℚ x)
    (hy : ∀ i j, algebraMap F E (Y i j) = ∑ s, algebraMap ℚ E (T s (i,j)) * x s) :
    structuralRank ℚ Y = Y.rank ∧ Y.rank = matrixSpaceRank ℚ (Submodule.span ℚ (Set.range T)) := by
  have hh := rational_hull_base E Y
  have hr := rank_base E Y
  have hs : structuralRank ℚ (Y.map (algebraMap F E)) = structuralRank ℚ Y :=
    congrArg (matrixSpaceRank ℚ) hh
  have h := structuralRank_specialization ℚ (Y.map (algebraMap F E)) T x hx hy
  rwa [hr, hs] at h

variable (p : ℕ) [Fact p.Prime] {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]

def generatorMatrix (e : H →+ G) (P : J → H) (log : G →+ (ρ → ℚ_[p])) :
    Matrix ρ J ℚ_[p] := Matrix.of fun i j => log (e (P j)) i

theorem generator_span_rank (e : H →+ G) (P : J → H) (log : G →+ (ρ → ℚ_[p]))
    (hlog : Continuous log) (Γ : AddSubgroup H) (hΓ : Γ = AddSubgroup.closure (Set.range P))
    (U : AddSubgroup G) (hU : IsOpen (U : Set G)) :
    Module.finrank ℚ_[p] (Submodule.span ℚ_[p] (log '' (closure (Γ.map e : Set G) ∩ (U : Set G)))) =
      (generatorMatrix p e P log).rank := by
  rw [log_span_closure_inter_open ℚ_[p] log hlog (Γ.map e) U hU, Matrix.rank_eq_finrank_span_cols]
  let V := Submodule.span ℚ_[p] (Set.range fun j => log (e (P j)))
  have ht : Γ ≤ V.toAddSubgroup.comap (log.comp e) := by
    rw [hΓ]
    rw [AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    change log (e (P j)) ∈ V
    exact Submodule.subset_span (Set.mem_range_self j)
  have heq : Submodule.span ℚ_[p] (log '' (Γ.map e : Set G)) = V := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ht hy
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      refine Submodule.subset_span ⟨e (P j), ⟨P j, ?_, rfl⟩, rfl⟩
      rw [hΓ]
      exact AddSubgroup.subset_closure (Set.mem_range_self j)
  rw [heq]
  rfl

theorem structural_dimension [Algebra ℚ_[p] E]
    (e : H →+ G) (P : J → H) (log : G →+ (ρ → ℚ_[p]))
    (hlog : Continuous log) (Γ : AddSubgroup H) (hΓ : Γ = AddSubgroup.closure (Set.range P))
    (U : AddSubgroup G) (hU : IsOpen (U : Set G))
    (T : σ → ρ × J → ℚ) (x : σ → E) (hx : AlgebraicIndependent ℚ x)
    (hy : ∀ i j, algebraMap ℚ_[p] E (log (e (P j)) i) =
      ∑ s, algebraMap ℚ E (T s (i,j)) * x s)
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℚ_[p] D]
    (exp : (ρ → ℚ_[p]) → G) (he : ContinuousOn exp (log '' (U : Set G)))
    (hinv : ∀ z ∈ U, exp (log z) = z)
    (c : G → D) (d : D → G) (hd : ∀ z ∈ U, d (c z) = z)
    (ha : AnalyticOnNhd ℚ_[p] (log ∘ d) (c '' (U : Set G)))
    (hb : AnalyticOnNhd ℚ_[p] (c ∘ exp) (log '' (U : Set G))) :
    let W := closure (Γ.map e : Set G) ∩ (U : Set G)
    ∃ S : Submodule ℚ_[p] (ρ → ℚ_[p]),
      Module.finrank ℚ_[p] S = structuralRank ℚ (generatorMatrix p e P log) ∧
      Module.finrank ℚ_[p] S = matrixSpaceRank ℚ (Submodule.span ℚ (Set.range T)) ∧
      ∃ V : Set S, IsOpen V ∧ ∃ a : W ≃ₜ V,
      (∀ z : W, (a z).val.val = log z) ∧
      (∀ y : V, (a.symm y).val = exp y.val.val) ∧
      (∃ f : D → S, AnalyticOnNhd ℚ_[p] f (c '' (U : Set G)) ∧ ∀ z : W, f (c z) = (a z).val) ∧
      (∃ g : S → D, AnalyticOnNhd ℚ_[p] g V ∧ ∀ y : V, g y.val = c (a.symm y)) := by
  intro W
  obtain ⟨hs, hm⟩ := rational_structuralRank_specialization (generatorMatrix p e P log) T x hx hy
  have hr := generator_span_rank p e P log hlog Γ hΓ U hU
  have hop : ∃ S : Submodule ℚ_[p] (ρ → ℚ_[p]),
      Module.finrank ℚ_[p] S = (generatorMatrix p e P log).rank ∧
      log '' W ⊆ (S : Set (ρ → ℚ_[p])) ∧ IsOpen {y : S | y.val ∈ log '' W} := by
    obtain ⟨B, hc, heq⟩ := closed_chart_subgroup (Γ.map e) U hU log hlog
    unfold W
    rw [← heq] at hr ⊢
    exact ⟨Submodule.span ℚ_[p] (B : Set (ρ → ℚ_[p])), hr, Submodule.subset_span,
      open_in_padic_span p B hc⟩
  obtain ⟨S, hS, hA⟩ := analytic_image p W (U : Set G) (fun _ hz => hz.2) log exp hlog he
    hinv c d hd ha hb _ hop
  exact ⟨S, hS.trans hs.symm, hS.trans hm, hA⟩

end
end Q484.Rank
