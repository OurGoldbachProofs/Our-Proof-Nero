import Q473Plus.Elliptic.Smith

noncomputable section
namespace Q473Plus.Elliptic
open Q473Plus.Exact Matrix Module Filter
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
variable {p m : ℕ} [Fact p.Prime]

theorem basisShift {S T : Submodule ℤ_[p] (Fin m → ℤ_[p])}
    (a b : Fin m → ℕ) (u v : Basis (Fin m) ℤ_[p] (Fin m → ℤ_[p]))
    (ha : Monotone a) (hb : Monotone b)
    (hs : S = Submodule.span ℤ_[p] (Set.range fun i => (p : ℤ_[p]) ^ a i • u i))
    (ht : T = Submodule.span ℤ_[p] (Set.range fun i => (p : ℤ_[p]) ^ b i • v i))
    (c : ℚ_[p]) (hc : c ≠ 0)
    (eq : T.map integralInclusion = (S.map integralInclusion).map (dilate c))
    (j : Fin m) : (b j : ℚ) - (a j : ℚ) = (c.valuation : ℚ) := by
  let D := Matrix.of fun i k => integralInclusion ((p : ℤ_[p]) ^ a k • u k) i
  have hD : columnLattice D = S.map integralInclusion := by
    rw [hs,Submodule.map_span,← Set.range_comp]
    rfl
  have hE : columnLattice (c • D) = T.map integralInclusion := by
    rw [eq,columnDilate,hD]
  simpa using smithShift D c hc _ _ (smithPresentation_of_basis D S u a ha hs hD)
    (smithPresentation_of_basis _ T v b hb ht hE) j

theorem correction (a : ℕ → ℕ) {N : ℕ}
    (law : ∀ n ≥ N, (a (n+3) : ℚ) - a (n+1) = 2 * ((a (n+2) : ℚ) - a n)) :
    ∃ (r : ℚ) (b : ℕ → ℚ), Function.Periodic b 2 ∧
      ∀ᶠ n in atTop, (a n : ℚ) = r * 2^n + b n := by
  let r := ((a (N+2) : ℚ) - a N) / (3 * 2^N)
  have h : ∀ n ≥ N, (a (n+2) : ℚ) - a n = r * (3 * 2^n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact (div_mul_cancel₀ _ (by positivity : (3 : ℚ)*2^N ≠ 0)).symm
    | succ n hn ih =>
      change (a (n+3) : ℚ) - a (n+1) = r * (3 * 2^(n+1))
      rw [law n hn,ih,pow_succ]
      ring
  obtain ⟨b,hb,he⟩ := periodicExtension (by decide : 0 < (2 : ℕ))
    (fun n => (a n : ℚ) - r*2^n) (eventually_atTop.mpr ⟨N,by
      intro n hn
      rw [pow_add]
      linarith only [h n hn]⟩)
  refine ⟨r,b,hb,he.mono ?_⟩
  intro n hn
  change (a n : ℚ) - r*2^n = b n at hn
  linarith

theorem tower {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (E : LayerCoordinates p (Fin 2) A.Points) [∀ n, Finite (PrimaryTower A p n)]
    (L : ℕ → Submodule ℤ_[p] (Triple ℚ_[p])) {N : ℕ}
    (step : ∀ n ≥ N, L (n+1) = bracketSpan (bracket ℤ_[p]) (L n))
    (frame : ∃ x y z, L N = lattice ℤ_[p] x y z)
    (nonzero : ∀ n ≥ N, L n ≠ ⊥)
    (action : Submodule ℤ_[p] (Triple ℚ_[p]) → Submodule ℤ_[p] (Fin 2 → ℚ_[p]))
    (scaling : ∀ M c, action (M.map (scale ℤ_[p] c)) = (action M).map (dilate c))
    (image : ∀ n ≥ N, (integralCoinvariants
      (LayerCoordinates.representation (Gal K) E).range n).map integralInclusion = action (L n)) :
    ∃ (a : ℕ → Fin 2 → ℕ) (r : Fin 2 → ℚ) (b : Fin 2 → ℕ → ℚ),
      (∀ n, Monotone (a n)) ∧
      (∀ n, Nonempty (PrimaryTower A p n ≃+ (∀ j, ZMod (p ^ a n j)))) ∧
      (∀ j, Function.Periodic (b j) 2) ∧
      ∀ᶠ n in atTop, ∀ j, (a n j : ℚ) = r j * 2^n + b j n := by
  choose u a ha hu hg using fun n => primaryOrderedFactors A E n
  have diff (n : ℕ) (hn : N ≤ n) (c : ℚ_[p]) (hc : c ≠ 0)
      (eq : L (n+2) = (L n).map (scale ℤ_[p] c)) (j : Fin 2) :
      (a (n+2) j : ℚ) - a n j = (c.valuation : ℚ) := by
    apply basisShift _ _ (u n) (u (n+2)) (ha n) (ha _) (hu n) (hu _) c hc _ j
    rw [image n hn,image (n+2) (by omega),eq,scaling]
  have law (j : Fin 2) (n : ℕ) (hn : N ≤ n) :
      (a (n+3) j : ℚ) - a (n+1) j = 2 * ((a (n+2) j : ℚ) - a n j) := by
    obtain ⟨c,hc,h,g⟩ := twoSteps L step frame nonzero n hn
    rw [diff (n+1) (by omega) _ (mul_ne_zero hc hc) g j,diff n hn _ hc h j,
      Padic.valuation_mul hc hc,Int.cast_add,two_mul]
  choose r b hb he using fun j => correction (fun n => a n j) (law j)
  exact ⟨a,r,b,ha,hg,hb,eventually_all.mpr he⟩

end Q473Plus.Elliptic
