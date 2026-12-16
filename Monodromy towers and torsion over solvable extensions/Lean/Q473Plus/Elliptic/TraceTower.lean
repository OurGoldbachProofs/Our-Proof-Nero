import Q473Plus.Elliptic.Axes
import Q473Plus.Elliptic.ActualTheta
import Q473Plus.Elliptic.Boundary

noncomputable section
namespace Q473Plus.Elliptic.Theta
open Q473Plus.Exact Matrix Filter
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem full_axes (C : Chart ℤ_[p] G) (H : Subgroup G)
    {d : ℤ_[p]} (hd : d ≠ 0) (h : axes (moduleOf C H) d) :
    Submodule.span ℚ_[p] (traceModule C H : Set (Triple ℚ_[p])) = ⊤ := by
  let L := Submodule.span ℚ_[p] (traceModule C H : Set (Triple ℚ_[p]))
  have mem (x : Triple ℤ_[p]) (hx : x ∈ moduleOf C H) : includeTriple x ∈ L := by
    have hm : tracePart x ∈ L := Submodule.subset_span ⟨x,hx,rfl⟩
    have e : tracePart x = ((2 : ℤ_[p]) : ℚ_[p]) • includeTriple x := by
      change includeTriple ((2 : ℤ_[p]) • x) = _
      rw [map_smul]
      rfl
    rw [e] at hm
    have hn : ((2 : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
      fun h => (by norm_num : (2 : ℤ_[p]) ≠ 0) (Subtype.ext h)
    simpa only [inv_smul_smul₀ hn] using L.smul_mem (((2 : ℤ_[p]) : ℚ_[p]))⁻¹ hm
  obtain ⟨a,b,c⟩ := h
  have dn : (d : ℚ_[p]) ≠ 0 := fun h => hd (Subtype.ext h)
  apply top_unique
  rintro ⟨u,v,w⟩ _
  have h1 := L.smul_mem (u/(d : ℚ_[p])) (mem _ a)
  have h2 := L.smul_mem (v/(d : ℚ_[p])) (mem _ b)
  have h3 := L.smul_mem (w/(d : ℚ_[p])) (mem _ c)
  change (u,v,w) ∈ L
  simpa [includeTriple,dn] using L.add_mem (L.add_mem h1 h2) h3

theorem traceTower {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (E : LayerCoordinates p (Fin 2) A.Points) [∀ n, Finite (PrimaryTower A p n)]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[p]))
    (ident : H = (LayerCoordinates.representation (Gal K) E).range)
    (N : ℕ) (C : Chart ℤ_[p] (Subgroup.derivedSeries H N))
    (c : Subgroup.derivedSeries H N → ℤ_[p]) (u : Subgroup.derivedSeries H N → ℤ_[p]ˣ)
    (hu : ∀ g, (u g : ℤ_[p]) = 1+c g)
    (form : ∀ g, dual H N g = rep (1+2*c g) (C.t g))
    (det : ∀ g, (dual H N g).det = 1)
    (small : ∀ x ∈ moduleOf C ⊤, ∀ y ∈ moduleOf C ⊤, (p : ℤ_[p]) ∣ 2 * pairing x y)
    (d : ℤ_[p]) (hd : d ≠ 0) (h : axes (moduleOf C ⊤) d) :
    (∃ (a : ℕ → Fin 2 → ℕ) (r : Fin 2 → ℚ) (b : Fin 2 → ℕ → ℚ),
      (∀ j, Monotone (a j)) ∧ (∀ i, Function.Periodic (b i) 2) ∧
      ∀ᶠ j in atTop, Nonempty (PrimaryTower A p j ≃+ (∀ i, ZMod (p ^ a j i))) ∧
        ∀ i, (a j i : ℚ) = r i * 2^j + b i j) ∧
    Two (fun j => Real.log (Nat.card (PrimaryTower A p j))) := by
  let Dn := Subgroup.derivedSeries (Subgroup.derivedSeries H N)
  apply boundary A E
  right
  refine ⟨fun j => traceModule C (Dn (j-N)),N+1,?_,?_,?_,?_⟩
  · intro j hj
    change traceModule C (Dn (j+1-N)) = bracketSpan _ (traceModule C (Dn (j-N)))
    obtain ⟨k,hk⟩ : ∃ k, j-N = k+1 := ⟨j-N-1,by omega⟩
    rw [show j+1-N = k+1+1 by omega,hk]
    unfold Dn
    rw [Subgroup.derivedSeries_succ,Subgroup.derivedSeries_succ]
    have sub : moduleOf C (Dn k) ≤ moduleOf C ⊤ :=
      Submodule.span_mono (Set.image_mono (by intro g _; trivial))
    exact transfer_step C (Dn k) (fun x hx y hy => small x (sub hx) y (sub hy))
  · exact (show (moduleOf C (Dn (N+1-N))).FG from IsNoetherian.noetherian _).map _
  · intro j _
    obtain ⟨e,he,ha⟩ := axes_all C hd h (j-N)
    exact full_axes C _ he ha
  · intro j hj
    rw [← ident]
    simpa only [Nat.add_sub_of_le (show N ≤ j by omega)] using
      actual_image H N (j-N) C c u hu form det

end Q473Plus.Elliptic.Theta
