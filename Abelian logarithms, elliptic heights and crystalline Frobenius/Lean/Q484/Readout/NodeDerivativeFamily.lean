import Q484.Readout.NodeDerivativeTranslate
import Q484.Readout.SectionEval
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase MvPolynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {I F : Type} [Field F] {n : ℕ}

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}

set_option maxHeartbeats 350000 in
theorem nodeSection_eval [Algebra K F] (B : RegularChart E.total base ρ)
    (σ : F →ₐ[K] ℂ) (u : fieldRows E.total ℂ)
    (hu : u.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ B.U)
    (v : Unit ⊕ (Option (Fin n) × ρ) → ℂ)
    (hv : ∀ j, v (.inr (none,j)) = sectionAt B (B.coord j) u)
    (p : MvPolynomial ρ K) :
    letI := (sectionConstants B).toAlgebra
    eval v (MvPolynomial.map σ.toRingHom
      (rename (fun j => Sum.inr (none,j)) (MvPolynomial.map (algebraMap K F) p))) =
      sectionRing B u.toMul hu (aeval B.coord p) := by
  letI := (sectionConstants B).toAlgebra
  let e : MvPolynomial ρ K →+* ℂ :=
    ((eval v).comp (MvPolynomial.map σ.toRingHom)).comp
      ((rename (fun j => Sum.inr (none,j))).toRingHom.comp (MvPolynomial.map (algebraMap K F)))
  let g : MvPolynomial ρ K →+* ℂ :=
    (sectionRing B u.toMul hu).comp (aeval B.coord).toRingHom
  change e p = g p
  have hx (j : ρ) : e (X j) = g (X j) := by
    change eval v (MvPolynomial.map σ.toRingHom
      (rename (fun a => Sum.inr (none,a)) (MvPolynomial.map (algebraMap K F) (X j)))) =
      sectionRing B u.toMul hu (aeval B.coord (X j))
    rw [map_X, rename_X, map_X, eval_X, aeval_X, hv, sectionAt, dite_eq_left hu, sectionRing_apply]
  induction p using MvPolynomial.induction_on with
  | C a =>
    change eval v (MvPolynomial.map σ.toRingHom
      (rename (fun j => Sum.inr (none,j)) (MvPolynomial.map (algebraMap K F) (C a)))) =
      sectionRing B u.toMul hu (aeval B.coord (C a))
    rw [map_C, rename_C, map_C, eval_C, aeval_C]
    exact (σ.commutes a).trans (sectionRing_constants B u.toMul hu a).symm
  | add p r hp hr => rw [e.map_add, g.map_add, hp, hr]
  | mul_X p j hp => rw [e.map_mul, g.map_mul, hp, hx]

set_option maxHeartbeats 350000 in
theorem nodeDerivativeFamily_points [Algebra K F] (B : RegularChart E.total base ρ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (h : complexExponential E exp)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (s : ℂ) (points : Option (Fin n) → fieldRows E.total ℂ)
    (hx : ∀ j, (points j).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ B.U)
    (Δ : Fin n → Γ(E.total.left, B.U) → Γ(E.total.left, B.U))
    (hΔ : ∀ u : fieldRows E.total ℂ, ∀ hu : u.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ B.U,
      ∀ a i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart B u hu a).germ ()) =
        sectionValue B.U (Δ i a) u.toMul.left hu)
    (P : Fin n → ρ → MvPolynomial ρ K)
    (hP : letI := (sectionConstants B).toAlgebra
          ∀ i j, aeval B.coord (P i j) = Δ i (B.coord j))
    (σ : F →ₐ[K] ℂ)
    (D : Fin n → Derivation F (MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
      (MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F))
    (hc : ∀ i, D i (X (.inl ())) = 0)
    (hf : ∀ i l j, D i (X (.inr (some l,j))) = 0)
    (hm : ∀ i j, D i (X (.inr (none,j))) =
      rename (fun u => Sum.inr (none,u)) (MvPolynomial.map (algebraMap K F) (P i j)))
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F) :
    let z := fun w : Fin n → ℂ => Sum.elim (fun _ : Unit => s)
      (fun ji : Option (Fin n) × ρ => sectionAt B (B.coord ji.2)
        (points ji.1 + exp (t.symm (if ji.1 = none then w else 0))))
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      HasSum (fun k => eval (z 0) (MvPolynomial.map σ.toRingHom (nodeDerivativePolynomial D q k)) *
        ∏ i, w i ^ k i) (eval (z w) (MvPolynomial.map σ.toRingHom q)) := by
  letI := (sectionConstants B).toAlgebra
  intro z
  let y := fun l j => sectionAt B (B.coord j) (points (some l))
  have hz : z = nodeTranslate B exp t (points none) s y := by
    funext w a
    rcases a with ⟨⟩ | ⟨(_ | l),j⟩ <;> simp [z, nodeTranslate, y]
    exact congrArg (sectionAt B (B.coord j))
      ((congrArg (fun a => points (some l) + exp a) t.symm.map_zero).trans
        ((congrArg (fun b => points (some l) + b) exp.map_zero).trans (add_zero _)))
  rw [hz]
  refine nodeTranslate_hasSum B h t _ (hx none) s y Δ hΔ σ.toRingHom D hc hf ?_ q
  obtain ⟨_,_,he,_⟩ := translatedSection B (points none) (hx none) 0 h t
  filter_upwards [he] with w hw
  obtain ⟨hu,_⟩ := hw
  let u := points none + exp (t.symm w)
  have hev := nodeSection_eval B σ u hu (nodeTranslate B exp t (points none) s y w)
    (fun _ => rfl)
  intro i j
  rw [hm, hev, hP, sectionRing_apply]
  change _ = sectionAt B _ u
  rw [sectionAt, dite_eq_left hu]

end
end Q484.Readout







