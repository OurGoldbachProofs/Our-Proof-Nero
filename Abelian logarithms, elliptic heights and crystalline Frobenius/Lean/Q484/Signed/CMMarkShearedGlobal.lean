import Q484.Signed.CMMarkShearedSymbol

namespace Q484.Signed
open Q484.HeightGrid
variable {K F I T : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Field F] [NumberField F] {c : I → F} {φ : MvPolynomial (MarkParam I T) F →+* K}
    {R : MarkParam I T → ℝ} {base N factor cut d j m : ℕ}

theorem cm_mark_sheared_global
    (P : Fin m → Polynomial (MvPolynomial (Fin m) (MvPolynomial (MarkParam I T) F)))
    (hd : ∀ i, (P i).natDegree ≤ 2) (hx : ∀ i, (P i).eval 1 = MvPolynomial.X i)
    (hi : ∀ t u k, clearsGrid 1 (cmShearCoeff P t u k))
    (hg : ∀ t u k, (cmShearCoeff P t u k).totalDegree ≤ 2 * ∑ i, t i)
    (S : Finset (Fin m → ℕ)) (h0 : 0 ∈ S)
    (hS : ∀ t ∈ S, ∀ u, u ≤ t → u ∈ S) (J α β : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (A D : ℝ) (a : (Fin m → ℕ) → K) (M : Matrix ↥S ↥S K),
      0 ≤ A → 1 ≤ D → (∀ t ∈ S, ∑ k, t k ≤ J) →
      CMMarkWeighted c φ R base N factor cut (fun t : ↥S => ∑ k, t.val k) d j A α β D M →
      CMJetError (fun t : ↥S => ∑ k, t.val k) A D ((1/2 : ℝ)^(cut+1)) (cmJetMatrix S a) M →
      ∃ Q : (Fin m → ℕ) → MvPolynomial (MarkParam I T) F,
        (∀ u, clearsGrid (jetDenominator base N factor cut (d+α*J) (j+β*J)) (Q u)) ∧
        (∀ u, (Q u).totalDegree ≤ cut+(d+α*J)+2*J) ∧
        ∀ u v, ‖cmJetMatrix S a u v - cmJetMatrix S (φ ∘ Q) u v‖ ≤
          A * D^J * B^J * (1/2 : ℝ)^(cut+1-2*J) := by
  let P' := fun i => (P i).map (MvPolynomial.map φ)
  have hd' : ∀ i, (P' i).natDegree ≤ 2 :=
    fun i => Polynomial.natDegree_map_le.trans (hd i)
  have hx' : ∀ i, (P' i).eval 1 = MvPolynomial.X i := by
    intro i
    have h := Polynomial.eval_map_apply (p := P i) (MvPolynomial.map φ) 1
    rw [map_one, hx, MvPolynomial.map_X] at h
    exact h
  obtain ⟨B,hB,H⟩ := cm_mark_sheared_toeplitz (c := c) (φ := φ) (R := R)
    (base := base) (N := N) (factor := factor) (cut := cut) (d := d) (j := j)
    P' hd' hx' S h0 hS J α β
  refine ⟨B,hB,?_⟩
  intro A D a M hA hD hr hM hU
  obtain ⟨Z,W,hw,hdw,he⟩ := H A D a M hA hD hr hM hU
  refine ⟨cmShearedSymbol S P W c J cut, ?_, ?_, ?_⟩
  · intro u
    exact cm_sheared_symbol_clear S P W c J cut u base N factor _ _ hw
      (fun t k => hi t.val u k)
  · intro u
    exact cm_sheared_symbol_degree S P W c J cut u _ _ hdw
      (fun t k => (hg t.val u k).trans (Nat.mul_le_mul_left _ (hr t.val t.property)))
  · have h : φ ∘ cmShearedSymbol S P W c J cut = cmShearedCoefficient S P' W c φ J cut :=
      funext fun u => cm_sheared_symbol_eval S P W c J cut u φ
    rw [h]
    exact he

end Q484.Signed
