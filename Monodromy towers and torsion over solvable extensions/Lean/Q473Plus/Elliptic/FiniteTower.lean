import Q473Plus.Elliptic.Three
import Q473Plus.Elliptic.ActualTheta
import Q473Plus.Elliptic.Boundary

noncomputable section
namespace Q473Plus.Elliptic.Theta
open Q473Plus.Exact Matrix Filter
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem finiteTower {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (E : LayerCoordinates p (Fin 2) A.Points) [∀ n, Finite (PrimaryTower A p n)]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[p]))
    (ident : H = (LayerCoordinates.representation (Gal K) E).range)
    (N : ℕ) (C : Chart ℤ_[p] (Subgroup.derivedSeries H N))
    (c : Subgroup.derivedSeries H N → ℤ_[p]) (u : Subgroup.derivedSeries H N → ℤ_[p]ˣ)
    (hu : ∀ g, (u g : ℤ_[p]) = 1+c g)
    (form : ∀ g, dual H N g = rep (1+2*c g) (C.t g))
    (det : ∀ g, (dual H N g).det = 1)
    (small : ∀ x ∈ moduleOf C ⊤, ∀ y ∈ moduleOf C ⊤, (p : ℤ_[p]) ∣ 2 * pairing x y)
    :
    (∃ (a : ℕ → Fin 2 → ℕ) (r : Fin 2 → ℚ) (b : Fin 2 → ℕ → ℚ),
      (∀ j, Monotone (a j)) ∧ (∀ i, Function.Periodic (b i) 2) ∧
      ∀ᶠ j in atTop, Nonempty (PrimaryTower A p j ≃+ (∀ i, ZMod (p ^ a j i))) ∧
        ∀ i, (a j i : ℚ) = r i * 2^j + b i j) ∧
    Two (fun j => Real.log (Nat.card (PrimaryTower A p j))) := by
  let Dn := Subgroup.derivedSeries (Subgroup.derivedSeries H N)
  let L := fun j => traceModule C (Dn (j-N))
  have image (j : ℕ) (hj : N+1 ≤ j) :
      (integralCoinvariants (LayerCoordinates.representation (Gal K) E).range j).map
        integralInclusion = act (L j) := by
    rw [← ident]
    simpa only [Nat.add_sub_of_le (show N ≤ j by omega)] using
      actual_image H N (j-N) C c u hu form det
  have nz (j : ℕ) (hj : N+1 ≤ j) : L j ≠ ⊥ := by
    intro hz
    have h := image j hj
    rw [hz] at h
    have zero : act (⊥ : Submodule ℤ_[p] (Triple ℚ_[p])) = ⊥ := by
      apply bot_unique
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,w,rfl⟩
      rw [show x = 0 from hx]
      have he : matrix (0 : Triple ℚ_[p]) = 0 := by
        ext i k
        fin_cases i <;> fin_cases k <;> simp [matrix]
      rw [he,Matrix.zero_mulVec]
      exact Submodule.zero_mem _
    rw [zero] at h
    have hb : integralCoinvariants (LayerCoordinates.representation (Gal K) E).range j = ⊥ := by
      apply bot_unique
      intro x hx
      have e : integralInclusion x ∈ (⊥ : Submodule ℤ_[p] (Fin 2 → ℚ_[p])) :=
        h ▸ (show integralInclusion x ∈
          (integralCoinvariants (LayerCoordinates.representation (Gal K) E).range j).map
            integralInclusion from ⟨x,hx,rfl⟩)
      change x = 0
      funext i
      apply Subtype.ext
      exact congrFun (show integralInclusion x = 0 from e) i
    have hr := primaryFullRank A E j
    rw [hb] at hr
    simp at hr
  have step (j : ℕ) (hj : N+1 ≤ j) :
      L (j+1) = bracketSpan (bracket ℤ_[p]) (L j) := by
    change traceModule C (Dn (j+1-N)) = bracketSpan _ (traceModule C (Dn (j-N)))
    obtain ⟨k,hk⟩ : ∃ k, j-N = k+1 := ⟨j-N-1,by omega⟩
    rw [show j+1-N = k+1+1 by omega,hk]
    unfold Dn
    rw [Subgroup.derivedSeries_succ,Subgroup.derivedSeries_succ]
    have sub : moduleOf C (Dn k) ≤ moduleOf C ⊤ :=
      Submodule.span_mono (Set.image_mono (by intro g _; trivial))
    exact transfer_step C (Dn k) (fun x hx y hy => small x (sub hx) y (sub hy))
  obtain ⟨a,r,b,ha,hg,hb,he⟩ := tower A E L step (three _) nz act act_scale image
  exact ⟨⟨a,r,b,ha,hb,he.mono fun j hj => ⟨hg j,hj⟩⟩,
    primaryTwo (X := fun j => ↥(PrimaryTower A p j)) Fact.out a r b hb
      (he.mono fun j hj => ⟨hg j,hj⟩)⟩

end Q473Plus.Elliptic.Theta
