import Q484.PositiveSection.LetterGoodArchPlaces
import Q484.PositiveSection.LetterGoodArchSingle
import Q484.Geometry.Points

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.PositiveSection
open NumberField Q484.Geometry Q484.Readout Q484.Local Q484.Division Filter

set_option maxHeartbeats 1500000 in
theorem letterGoodArchPowerFamily {K : Type} [Field K] [NumberField K]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n : ℕ} {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (P : E.points)
    (h : ∀ σ : K →+* ℂ, letI := σ.toAlgebra;
      ∃ (ε : ℝ) (v : ℕ), 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
      ∀ [NeZero N] {L : Type} [Field L] [Algebra K L] (ψ : L →ₐ[K] ℂ)
        (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L),
        N • Q = restrictPoints E.total (fieldPointArrow K L) P → Function.Injective label →
        ∃ bad : Fin N → Finset (Fin n → ZMod N),
          (∀ t, (bad t).card * ⌊(N : ℝ)^ε⌋₊ ≤ Nat.card (Fin n → ZMod N)) ∧
          ∀ x : FullGrid (Fin n) N, x.2.1 ∉ bad x.1 → (∀ i, x.2.2 i ∉ bad 0) →
            rowHeight C Q label x ψ.toRingHom ≤ (N : ℝ)^v) :
    ∃ (ε : ℝ) (v : ℕ), 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    ∀ [NeZero N] {L : Type} [Field L] [NumberField L] [Algebra K L]
      (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L),
      N • Q = restrictPoints E.total (fieldPointArrow K L) P → Function.Injective label →
      ∀ {q : ℕ}, q * (n+1) ≤ ⌊(N : ℝ)^ε⌋₊ →
      ∃ arch : InfinitePlace L → FullGrid (Fin n) N → Prop,
        (∀ l x, (Finset.univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
          ¬ arch l (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
            Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
        ∀ l x, arch l x → rowHeight C Q label x l.embedding ≤ (N : ℝ)^v := by
  choose ε v he hv using h
  have hmin : ∃ a : ℝ, 0 < a ∧ ∀ σ, a ≤ ε σ := by
    cases isEmpty_or_nonempty (K →+* ℂ) with
    | inl h₀ => exact ⟨1, zero_lt_one, fun σ => isEmptyElim σ⟩
    | inr h₀ =>
      obtain ⟨σ,_,hσ⟩ := Finset.exists_min_image Finset.univ ε Finset.univ_nonempty
      exact ⟨ε σ, he σ, fun τ => hσ τ (Finset.mem_univ _)⟩
  obtain ⟨a,ha,hε⟩ := hmin
  let d := ∑ σ, v σ
  refine ⟨a,d,ha,?_⟩
  filter_upwards [Filter.eventually_all.mpr hv, eventually_ge_atTop 1] with N hN hn
  intro _ L _ _ _ Q label hQ hi q hq
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have rows (l : InfinitePlace L) :
      ∃ bad : Fin N → Finset (Fin n → ZMod N),
        (∀ t, (bad t).card * (q * (1 * (n+1))) ≤ Nat.card (Fin n → ZMod N)) ∧
        ∀ x : FullGrid (Fin n) N, x.2.1 ∉ bad x.1 → (∀ i, x.2.2 i ∉ bad 0) →
          rowHeight C Q label x l.embedding ≤ (N : ℝ)^d := by
    let σ := l.embedding.comp (algebraMap K L)
    letI := σ.toAlgebra
    let ψ : L →ₐ[K] ℂ := { l.embedding with commutes' := fun _ => rfl }
    obtain ⟨bad,hb,hh⟩ := hN σ ψ Q label hQ hi
    refine ⟨bad, ?_, ?_⟩
    · intro t
      rw [one_mul]
      exact (Nat.mul_le_mul_left _ (hq.trans (Nat.floor_mono
        (Real.rpow_le_rpow_of_exponent_le hn' (hε σ))))).trans (hb t)
    · intro x hx hx'
      have hd : v σ ≤ d :=
        Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ σ)
      exact (hh x hx hx').trans (pow_le_pow_right₀ hn' hd)
  choose bad hb hh using rows
  let good := fun (l : InfinitePlace L) (t : Fin N) (y : Fin n → ZMod N) => y ∉ bad l t
  refine letterGoodArchSingle (fun (l : InfinitePlace L) x => rowHeight C Q label x l.embedding)
    ((N : ℝ)^d) (fun l => archGridGood (k := 1) (good l)) ?_ ?_
  · intro l x
    exact archFraction (by decide : 0 < 1) (good l) (bad l) (fun _ _ hy => hy) (hb l) x
  · intro l x hx i
    exact hh l (x i) (hx i).1 (hx i).2

end Q484.PositiveSection
