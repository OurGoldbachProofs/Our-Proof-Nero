import Q484.Mixed.Statement

open Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

theorem empty_abelian_readout_iff {K L I T : Type} [Field K] [Field L]
    [Algebra K L] [IsEmpty I] (x : I → L) (y : T → L) :
    AlgebraicIndependent K (Sum.elim x y) ↔ AlgebraicIndependent K y := by
  constructor
  · intro h
    exact h.comp (Sum.inr : T → I ⊕ T) (by intro a b e; exact Sum.inr.inj e)
  · intro h
    let r : I ⊕ T → T := Sum.elim isEmptyElim id
    have hinv : Function.LeftInverse (Sum.inr : T → I ⊕ T) r := by
      rintro (i | t)
      · exact isEmptyElim i
      · rfl
    have he : Sum.elim x y = y ∘ r := by
      funext s
      cases s with
      | inl i => exact isEmptyElim i
      | inr t => rfl
    rw [he]
    exact h.comp r hinv.injective

variable {K L I : Type} [Field K] [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [Fintype I] [IsEmpty I]

theorem empty_abelian_normalized (A : AbelianVariety K) (p : ℕ)
    (C : A.parameters I) :
    A.normalizedLog p C (0 : A.points →+ (I → L)) := by
  intro x
  refine ⟨1, Nat.one_pos, fun m _ => ?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  exact isEmptyElim i

theorem empty_abelian_mixed_iff (A : AbelianVariety K) (p : ℕ)
    (C : A.parameters I) (x : A.points) (hx : A.cyclicDense x) :
    (∃ log : A.points →+ (I → L), A.normalizedLog p C log ∧
      ∀ z : A.points, A.cyclicDense z →
      ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
      ∀ a : T → Kˣ, independentModP u a →
      ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
        AlgebraicIndependent K (Sum.elim (log z) (fun i => (f (a i)).toAdd))) ↔
    (∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
      ∀ a : T → Kˣ, independentModP u a →
      ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
        AlgebraicIndependent K (fun i => (f (a i)).toAdd)) := by
  constructor
  · rintro ⟨log, _, h⟩ T _ u hu a ha f hf
    exact (empty_abelian_readout_iff _ _).mp (h x hx T u hu a ha f hf)
  · intro h
    refine ⟨0, empty_abelian_normalized A p C, ?_⟩
    intro z _ T _ u hu a ha f hf
    exact (empty_abelian_readout_iff _ _).mpr (h T u hu a ha f hf)

end Q484.Mixed
