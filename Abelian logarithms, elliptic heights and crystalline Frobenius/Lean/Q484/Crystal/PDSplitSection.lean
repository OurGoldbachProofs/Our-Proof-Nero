import Q484.Crystal.PDSplit

namespace Q484.Crystal
open TrivSqZeroExt Polynomial KaehlerDifferential
universe u
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Module Aᵐᵒᵖ M] [IsCentralScalar A M] {I : Ideal A} (h : DividedPowers I)

theorem splitPD_inl : h.IsDPMorphism (splitPD h M) (algebraMap A (TrivSqZeroExt A M)) := by
  refine ⟨Ideal.map_le_iff_le_comap.mpr ?_, ?_⟩
  · intro x hx
    exact hx
  · intro n x _
    apply TrivSqZeroExt.ext
    · rfl
    · cases n with
      | zero => rfl
      | succ n => exact (smul_zero (h.dpow n x) : _ • (0 : M) = 0)

theorem splitPD_section (s : A →+* TrivSqZeroExt A M)
    (hs : ∀ x, (s x).fst = x)
    (hd : ∀ x ∈ I, ∀ n : ℕ, (s (h.dpow (n+1) x)).snd = h.dpow n x • (s x).snd) :
    h.IsDPMorphism (splitPD h M) s := by
  refine ⟨Ideal.map_le_iff_le_comap.mpr ?_, ?_⟩
  · intro x hx
    change (s x).fst ∈ I
    rwa [hs]
  · intro n x hx
    apply TrivSqZeroExt.ext
    · change h.dpow n (s x).fst = (s (h.dpow n x)).fst
      rw [hs,hs]
    · cases n with
      | zero => rw [h.dpow_zero hx,map_one]; rfl
      | succ n =>
        change h.dpow n (s x).fst • (s x).snd = (s (h.dpow (n+1) x)).snd
        rw [hs,hd x hx]

theorem splitPD_difference (s t : A →+* TrivSqZeroExt A M)
    (hs : ∀ x, (s x).fst = x) (ht : ∀ x, (t x).fst = x) (x : A) :
    t x - s x ∈ splitIdeal I M ∧
      ∀ n : ℕ, 2 ≤ n → (splitPD h M).dpow n (t x - s x) = 0 := by
  have e : t x - s x = inr ((t x).snd - (s x).snd) := by
    ext <;> simp [hs,ht]
  rw [e]
  exact ⟨I.zero_mem,splitPD_high h _⟩

theorem splitPD_small {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {K : Ideal B} (k : DividedPowers K) (s t : B →+* DualNumber B)
    (hs : ∀ x, (s x).fst = x) (ht : ∀ x, (t x).fst = x) (x : B)
    (G : Ω[R[X]⁄R] →ₗ[R] DualNumber B)
    (dG : ∀ P, G (D R R[X] P) = aeval (t x) P - aeval (s x) P)
    (sG : ∀ (P : R[X]) w, G (P • w) = aeval (s x) P * G w)
    (w : Ω[R[X]⁄R]) :
    lineIntegral (splitPD k B) (s x) (t x - s x) w = G w := by
  obtain ⟨hd,high⟩ := splitPD_difference k s t hs ht x
  exact lineIntegral_small _ _ _ hd high G dG sG w

theorem splitPD_nonlinear_small {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {K : Ideal B} (k : DividedPowers K) (s t : B →+* DualNumber B)
    (hs : ∀ x, (s x).fst = x) (ht : ∀ x, (t x).fst = x) (x : B)
    (G : Ω[R[X]⁄R] →ₗ[R] DualNumber B)
    (dG : ∀ P, G (D R R[X] P) = aeval (t x) P - aeval (s x) P)
    (sG : ∀ (P : R[X]) w, G (P • w) = aeval (s x) P * G w)
    (Q : R[X]) (w : Ω[R[X]⁄R]) :
    lineIntegral (splitPD k B) (aeval (s x) Q) (aeval (t x) Q - aeval (s x) Q) w =
      G ((polynomialEquiv R w).comp Q • D R R[X] Q) := by
  have hd := (splitPD_difference k s t hs ht x).1
  have e := pdIntegral_comp (splitPD k B) hd (s x)
    ((polynomialEquiv R w).map (algebraMap R (DualNumber B)))
    (Q.map (algebraMap R (DualNumber B)))
  rw [show s x + (t x - s x) = t x by abel, eval_map, eval_map,
    ← aeval_def, ← aeval_def] at e
  rw [← splitPD_small k s t hs ht x G dG sG]
  change _ = pdEvaluate _ _ (pdIntegral (s x)
    ((polynomialEquiv R ((polynomialEquiv R w).comp Q • D R R[X] Q)).map
      (algebraMap R (DualNumber B))))
  rw [map_smul, polynomialEquiv_D, smul_eq_mul, Polynomial.map_mul,
    Polynomial.map_comp, ← derivative_map]
  exact e.symm

end Q484.Crystal
