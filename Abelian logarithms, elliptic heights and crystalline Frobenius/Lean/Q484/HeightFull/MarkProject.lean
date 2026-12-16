import Q484.HeightFull.BernardiGrid
import Q484.Signed.CMReceivingFrame
import Q484.Division.ReceivePadic

namespace Q484.Height
open Q484.Signed Q484.Crystal Q484.HeightGrid Q484.Division
open NumberField IsDedekindDomain MvPolynomial
noncomputable section

variable {G : Type*} [AddCommGroup G] {I K : Type} [Field K] [LinearOrder I]

/-- The uncorrected sigma ratio carries no extra quadratic term in the central
coordinate. The correction occurs in the subsequent height identity. -/
def bernardiGridFrame (g : Kˣ →* Multiplicative K) (S : K → K)
    (x : G → ℚ) (q : G →+ K) (P : I → G) (m : ℕ) (chi s : I → K) :
    MarkParam I (PairIndex I) → K :=
  cmReceivingFrame g S (fun i => (m : K) * q (P i)) chi s
    (fun i => (Nat.sqrt (x (m • P i)).den : K))
    (fun e => (Nat.sqrt (x (m • (P e.val.1 + P e.val.2))).den : K)) 0

theorem project_bernardiGridFrame (g : Kˣ →* Multiplicative K) (S : K → K)
    (x : G → ℚ) (q : G →+ K) (P : I → G) (m : ℕ) (chi s : I → K) :
    let t := fun i => chi i - 1 / s i
    let z := bernardiGridFrame g S x q P m chi s
    projectMarks z = Sum.elim (fun i : I × Fin 2 =>
      if i.2 = 0 then (m : K) * q (P i.1) else t i.1)
      (bernardiGridMark (bernardiUpperLog g) x (S ∘ q) q P m t) ∧
    ∀ i, z (.inr i) = chi i := by
  intro t z
  refine ⟨?_,fun _ => rfl⟩
  funext i
  cases i with
  | inl i => rfl
  | inr e =>
    simp only [z,projectMarks,bernardiGridFrame,cmReceivingFrame,Sum.elim_inl,
      Sum.elim_inr,cmCentralValue,bernardiGridMark,t,Function.comp_apply,
      map_nsmul,nsmul_eq_mul,map_add,mul_add,zero_mul,add_zero]

/-- All receiving places see the same rational p-adic tuple, including the
auxiliary direction. The radius bound and the vanishing test transport together. -/
theorem padic_mark_batch {I J Base : Type} [Field Base] [NumberField Base]
    (F : Type) [Field F] [NumberField F] [Algebra Base F] (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (x : MarkParam I J → ℚ_[p]) :
    ∃ emb : ∀ v, ℚ_[p] →ₐ[ℚ] receiveField F p place v,
      (∀ v j, ‖emb v (x j)‖ = ‖x j‖) ∧
      (∀ v (f : MvPolynomial (MarkIndex I J) ℚ),
        aeval (projectMarks (emb v ∘ x)) f = 0 ↔ aeval (projectMarks x) f = 0) ∧
      ∀ (R : MarkParam I J → ℝ) (decay : ℝ),
        (∀ j, ‖x (.inl j)‖ ≤ R (.inl j) * (2 : ℝ)^(-decay)) →
        ∀ v j, ‖emb v (x (.inl j))‖ ≤ R (.inl j) * (2 : ℝ)^(-decay) := by
  let emb := fun v => (algebraMap ℚ_[p] (receiveField F p place v)).toRatAlgHom
  have norm (v) (j) : ‖emb v (x j)‖ = ‖x j‖ := by
    change ‖algebraMap ℚ_[p] (receiveField F p place v) (x j)‖ = _
    exact norm_algebraMap' _ _
  refine ⟨emb,norm,?_,fun R decay bound v j => by rw [norm]; exact bound j⟩
  intro v f
  have h : (emb v).comp (aeval (projectMarks x)) =
      aeval (projectMarks (emb v ∘ x)) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rfl
  rw [← h,AlgHom.comp_apply,map_eq_zero_iff (emb v) (emb v).injective]

end
end Q484.Height


