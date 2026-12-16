import Q484.MovingCompare.OrbitLetters
namespace Q484.MovingCompare
open Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {X : Type} [Fintype X] [DecidableEq X]


variable {Ξ : Type}

theorem orbit_letters_of_split {A I H : Type} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype H] [DecidableEq H]
    {j M : ℕ} (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K) (x : ℝ)
    (Z : Ξ → Matrix X X K) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (encode : Fin (m*s) × Bool → ((Fin j → ℤ) ⊕ Finset (Fin j)) → Ξ)
    (ha : ∀ t z, ∀ a ∈ digits t z, ∃ l, boundedLetter M l ∧ encode t l = a)
    (i : Matrix ((H × A) × I) X ℂ) (p : Matrix X ((H × A) × I) ℂ) (hip : p*i = 1)
    (U V B δ C : ℝ) (hU : ∀ x y, ‖i x y‖ ≤ U) (hV : ∀ x y, ‖p x y‖ ≤ V)
    (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (core : Ξ → Matrix X X ℂ) (blocks : Ξ → A → Matrix H H ℂ)
    (r cost : ℕ)
    (hsplit : ∀ t l, boundedLetter M l → let a := encode t l
      ∃ L E : Matrix X X ℂ, (Z a).map (orbitEmbedding τ g) = core a + L + E ∧
      L.rank ≤ r ∧ (∀ j y, ‖core a j y‖ ≤ B) ∧ ∀ j y, ‖E j y‖ ≤ δ)
    (hgrid : ∀ t l, boundedLetter M l → let a := encode t l
      (i * core a * p - repeatedBlock I (Matrix.blockDiagonal (blocks a))).rank ≤ cost)
    (hblock : ∀ t l, boundedLetter M l → ∀ b j y, ‖blocks (encode t l) b j y‖ ≤ C) :
    ∃ v : OrbitLetters τ g x Z digits, Fintype.card v.A = Fintype.card A ∧
      Fintype.card v.I = Fintype.card I ∧ Fintype.card v.H = Fintype.card H ∧
      v.U = U ∧ v.V = V ∧ v.digitSize = B+δ ∧ v.digitError = δ ∧ v.matrixSize = C ∧
      (∀ t l, boundedLetter M l → (v.error (encode t l)).rank ≤ r) ∧
      (∀ a, v.cost a = cost) := by
  classical
  let valid := fun a => ∃ t l, boundedLetter M l ∧ encode t l = a
  have hs (a : Ξ) : ∃ L E : Matrix X X ℂ, valid a →
      (Z a).map (orbitEmbedding τ g) = core a + L + E ∧ L.rank ≤ r ∧
      (∀ j y, ‖core a j y‖ ≤ B) ∧ ∀ j y, ‖E j y‖ ≤ δ := by
    by_cases h : valid a
    · obtain ⟨t,l,hl,rfl⟩ := h
      obtain ⟨L,E,h⟩ := hsplit t l hl
      exact ⟨L,E,fun _ => h⟩
    · exact ⟨0,0,fun h' => (h h').elim⟩
  choose L E he using hs
  let v : OrbitLetters τ g x Z digits :=
    { A := A, I := I, H := H, core := core, error := L, ε := E, i := i, p := p, hip := hip,
      M := blocks, cost := fun _ => cost, digitSize := B+δ, digitError := δ, matrixSize := C,
      hDigit := hB.trans (le_add_of_nonneg_right hδ), hError := hδ,
      split := by
        intro t z _ a h
        obtain ⟨h₁,_,h₂,h₃⟩ := he a ⟨t,ha t z a h⟩
        exact ⟨h₁,fun b c => ⟨(h₂ b c).trans (le_add_of_nonneg_right hδ),
          (norm_add_le _ _).trans (add_le_add (h₂ b c) (h₃ b c)),h₃ b c⟩⟩
      grid := by
        intro t z _ a h
        obtain ⟨l,hl,rfl⟩ := ha t z a h
        exact hgrid t l hl
      hM := by
        intro t z _ a h
        obtain ⟨l,hl,rfl⟩ := ha t z a h
        exact hblock t l hl
      U := U, V := V, hU := hU, hV := hV }
  exact ⟨v,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    fun t l hl => (he _ ⟨t,l,hl,rfl⟩).2.1, fun _ => rfl⟩

end
end Q484.MovingCompare
