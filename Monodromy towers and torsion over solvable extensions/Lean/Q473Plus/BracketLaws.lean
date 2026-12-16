import Q473Plus.Exact.MixedDepth
import Q473Plus.UnorderedPair
import Q473Plus.Exact.ComponentOperators
import Q473Plus.Exact.BracketColumns
import Q473Plus.Exact.PhaseImage
import Q473Plus.Exact.FixedSupport
import Q473Plus.PairSpectrum
import Q473Plus.Exact.ActiveSimple
import Q473Plus.Exact.BlockSpan
import Q473Plus.Exact.PhaseRational
import Q473Plus.Exact.PhaseInner
import Q473Plus.Exact.ProjectedFamily
import Q473Plus.BettiLaws
import Q473Plus.ActiveSpectrum
import Q473Plus.Exact.UniformInner
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Exact Matrix Filter Topology

variable {p g d : ℕ} [Fact p.Prime]

open Q473.DepthBridge Q473.Division Q473.CountBridge Q473.Height
open UniformBombieriLang.UniformPoints.PointBounds

inductive BracketData (analytic : GeometricUniformisation) (i : Member g d) (p : ℕ)
    [Fact p.Prime] : Prop where
  | compact
    {S I J K : Type} [Finite S] [Fintype I] [Fintype J] [Fintype K]
    (A U : Matrix (Fin (2*g)) (Fin (2*g)) ℚ_[p]) (ua : U * A = 1)
    (u : ℕ → S) (D : ℕ → I → ℤ)
    (moving : I → Prop) (zero : ∀ i, ¬ moving i → ∀ᶠ n in atTop, D n i = 0)
    {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (B : M →ₗ[R] M →ₗ[R] M) (scale : ({i // moving i} → ℤ) → M →ₗ[R] M)
    (compose : ∀ a b x, scale a (scale b x) = scale (a+b) x) (unit : ∀ x, scale 0 x = x)
    (compat : ∀ a x y, B (scale a x) (scale a y) = scale (a+a) (B x y))
    (F : S → Submodule R M) (inj : Function.Injective F)
    (depth : Submodule R M → {i // moving i} → ℤ)
    (norm : ∀ s a, depth ((F s).map (scale a)) = a)
    (start : ℕ)
    (bracket : ∀ n ≥ start, (F (u (n+1))).map (scale (fun i => D (n+1) i.val)) =
      bracketSpan B ((F (u n)).map (scale (fun i => D n i.val))))
    (diverge : ∀ i, moving i → ∀ c : ℚ, ∃ k, ∀ n ≥ k, c < (D n i : ℚ))
    (T : Fin (2*g) → Finset I) (ht : ∀ j, (T j).Nonempty)
    (v : S → K ⊕ (J × Fin (2*g)) → I → Fin (2*g) → ℚ_[p])
    (gen : ProjectedFamily (LayerCoordinates.representation (Gal i.K)
        (actualCoordinates analytic p i)).range u D v)
    [DecidableEq I]
    {V : Type} [AddCommGroup V] [Module ℚ_[p] V]
    (w : S → J → V) (span : ∀ s, Submodule.span ℚ_[p] (Set.range (w s)) = ⊤)
    (P : I → Module.End ℚ_[p] V)
    (fixed : ∀ s k, ∃ i, ∀ l, l ≠ i → v s (.inl k) l = 0)
    {Y : Type} (act : Y → Module.End ℚ_[p] (Fin (2*g) → ℚ_[p]))
    (W : Fin (2*g) → Submodule ℚ_[p] (Fin (2*g) → ℚ_[p]))
    (mem : ∀ j, Pi.single j (1 : ℚ_[p]) ∈ W j)
    (simple : ∀ j, ∀ M : Submodule ℚ_[p] (Fin (2*g) → ℚ_[p]), M ≤ W j →
      (∀ a x, x ∈ M → act a x ∈ M) → M = ⊥ ∨ M = W j)
    (fixedV : K → I → Fin (2*g) → ℚ_[p])
    (independent : ∀ s k l, U *ᵥ v s (.inl k) l = fixedV k l)
    (op : I → V →ₗ[ℚ_[p]] Module.End ℚ_[p] (Fin (2*g) → ℚ_[p]))
    (basis : Fin (2*g) → Fin (2*g) → ℚ_[p])
    (orth : ∀ i l y, op l (P i y) = if l = i then op i y else 0)
    (cols : ∀ s j x l, U *ᵥ v s (.inr (j,x)) l = op l (w s j) (basis x))
    (fixedSupport : ∀ k l j, fixedV k l j ≠ 0 → l ∈ T j)
    (project : Fin (2*g) → Module.End ℚ_[p] (Fin (2*g) → ℚ_[p]))
    (into : ∀ j x, project j x ∈ W j)
    (coord : ∀ j x, project j x j = x j)
    (comm : ∀ j l y x, project j (op l y x) = op l y (project j x))
    (active : ∀ j l, (∃ y z, z ∈ W j ∧ op l y z ≠ 0) → l ∈ T j)
    (operatorStable : ∀ l j y z, z ∈ W j → op l y z ∈ W j)
    (moves : ∀ j, ∀ l ∈ T j,
      (∃ x ∈ W j, x ∈ Submodule.span ℚ_[p] (Set.range fun k => fixedV k l) ∧ x ≠ 0) ∨
      ∃ y z, z ∈ W j ∧ z ∈ Submodule.span ℚ_[p] (Set.range basis) ∧ op l y z ≠ 0)
    (stable : ∀ j a x, x ∈ W j → act a x ∈ W j)
    (fixedStable : ∀ l a k, act a (fixedV k l) ∈
      Submodule.span ℚ_[p] (Set.range fun h => fixedV h l))
    (ideal : ∀ l a y, act a * op l y - op l y * act a ∈ LinearMap.range (op l))
    (inv : ∀ a i, act a (basis i) ∈ Submodule.span ℚ_[p] (Set.range basis)) :
    BracketData analytic i p

theorem BracketData.spectrum {analytic : GeometricUniformisation} {i : Member g d}
    (h : BracketData analytic i p)
    [∀ n, Finite (torsionOver i.variety (solvableLayer i.K n))] :
    LocalSpectrum i.variety p := by
  letI : ∀ n, Finite (PrimaryTower i.variety p n) := fun n => primaryFinite i.variety p n
  cases h with
  | compact A U ua u D moving zero B scale compose unit compat F inj readDepth norm start bracketStep diverge T ht v gen w span P fixed act W mem simple fixedV independent op basis orth cols fixedSupport project into coord comm active opStable moves stable fixedStable ideal inv =>
    obtain ⟨q,hq,cycle,ρ,β,pos,per,depth⟩ := mixed_depth u D moving zero B scale compose unit
      compat F inj readDepth norm start bracketStep diverge
    let ev := componentEval op basis
    have eval : ∀ l j y, ev j l y = op l y (basis j) := fun _ _ _ => rfl
    have proj := component_projection op basis P orth
    have support : ∀ s j k l, (U *ᵥ v s j k) l ≠ 0 → k ∈ T l := by
      rintro s (k|⟨j,x⟩) i l
      · rw [independent]; exact fixedSupport k i l
      · rw [cols]; exact component_support op basis W T project into coord comm active x i (w s j) l
    have bracket (l a) := bracket_columns (fun x => ev x l) (op l) basis (eval l)
      (act a) (ideal l a) (inv a)
    have nonzero (s j l) (hl : l ∈ T j) := phase_image_nonzero (w s) (span s)
      (fun k => U *ᵥ v s k l) (fun x => ev x l) (fun k x => cols s k x l) (W j)
      (by
        simp only [independent]
        exact (moves j l hl).imp_right (moved_column (fun x => ev x l) (op l) basis
          (eval l) (W j) (opStable l j)))
    have closed (s l a) := phase_image_stable (w s) (span s)
      (fun k => U *ᵥ v s k l) (fun x => ev x l) (fun k x => cols s k x l) (act a)
      (by simpa only [independent] using fixedStable l a) (bracket l a)
    have separate (s) := mixed_separation (w s) (span s) P ev proj
      (fun j l => U *ᵥ v s j l) (fixed_separation _ (by
        intro k
        obtain ⟨i,h⟩ := fixed s k
        exact ⟨i,fun l hl => by simp [h l hl]⟩)) (cols s)
    have full := fun s j l hl => active_simple (fun k => U *ᵥ v s k l) act (W j) _ (mem j)
      (simple j) (nonzero s j l hl) (stable j) (closed s l)
    have blocks := fun s j l hl => block_span (fun k m => U *ᵥ v s k m) l j (separate s l) (full s j l hl)
    obtain ⟨c,clear⟩ := phase_rational U T v blocks
    obtain ⟨W,hw,inside⟩ := phase_inner U D T ht _ c u v (gen.generates _) clear
    exact unordered_pair_spectrum analytic i A U ua u hq cycle D ρ β pos per depth T ht v
      (gen.generates _) support W hw inside

theorem global_laws_from_brackets (hg : 0 < g) (hd : 0 < d)
    (jacobian : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (goel : GoelTheorem) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (lang : Uniform) (families : ∀ p : ℕ, ∀ [hp : Fact p.Prime], BettiFamily g d p analytic)
    (gen : ∀ i : Member g d, ∀ p : ℕ, ∀ [Fact p.Prime], BracketData analytic i p) :
    FilteredFiniteness g d ∧
    (∃ n, ∀ i : Member g d, ∀ p : ℕ, p.Prime → SpectrumBound i p n) ∧
    ∀ i : Member g d, LogLaw (fun h =>
      Real.log (Nat.card (i.variety.fieldTorsion (solvableLayer i.K h)))) := by
  apply global_laws_from_betti hg hd jacobian serre goel analytic semisimple lattices
    poincare quotients lang families
  intro i p hp
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,b⟩ := solvable_torsion_of_jacobian hg hd jacobian serre goel analytic
    semisimple lattices poincare quotients
  letI : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)) := by
    intro h
    obtain ⟨_,bound⟩ := geometric_of_field_card (b h)
    exact (bound i.K i.variety i.dimension i.degree i.nonCM).1
  exact (gen i p).spectrum
end Q473Plus
