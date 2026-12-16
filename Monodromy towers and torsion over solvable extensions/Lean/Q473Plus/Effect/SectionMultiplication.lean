import Q473Plus.Effect.VeroneseStage
namespace Q473Plus.Effect
open Matrix Filter
open scoped Pointwise
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {a m n : ℕ}

theorem word_range (x : Fin n → S) (a : ℕ) :
    Set.range (fun w : Fin a → Fin n => ∏ i, x (w i)) = Set.range x ^ a := by
  induction a with
  | zero =>
    ext z
    simp
  | succ a ih =>
    rw [pow_succ',← ih]
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨_,⟨w 0,rfl⟩,_,⟨fun i => w i.succ,rfl⟩,(Fin.prod_univ_succ (fun i => x (w i))).symm⟩
    · rintro ⟨_,⟨j,rfl⟩,_,⟨w,rfl⟩,rfl⟩
      exact ⟨Fin.cons j w,by simp [Fin.prod_univ_succ]⟩

theorem product_surjective (A : Matrix (Fin m) (Fin a → Fin n) K)
    (x : Fin n → S) (E : (Fin m → K) →ₗ[K] S) (inj : Function.Injective E)
    (col : ∀ w, E (A.col w) = ∏ i, x (w i))
    (cover : LinearMap.range E ≤ (Submodule.span K (Set.range x)) ^ a) :
    Function.Surjective A.mulVec := by
  change Function.Surjective A.mulVecLin
  rw [← LinearMap.range_eq_top,Matrix.range_mulVecLin]
  apply top_unique
  intro y _
  have h := cover (LinearMap.mem_range_self E y)
  have eq : E '' Set.range A.col = Set.range x ^ a := by
    rw [← Set.range_comp,← word_range x a]
    exact congrArg Set.range (funext col)
  rw [Submodule.span_pow,← eq,← Submodule.map_span] at h
  obtain ⟨z,hz,he⟩ := h
  exact inj he ▸ hz

theorem product_of_embedding (A : Matrix (Fin m) (Fin a → Fin n) K)
    (x : Fin n → S) (E : (Fin m → K) →ₗ[K] S) (inj : Function.Injective E)
    (col : ∀ w, E (A.col w) = ∏ i, x (w i))
    (V : Submodule K S) (b : ℕ)
    (base : V^b ≤ Submodule.span K (Set.range x))
    (high : LinearMap.range E ≤ V^(b*a)) :
    Function.Surjective A.mulVec := by
  apply product_surjective A x E inj col
  rw [pow_mul] at high
  refine high.trans ?_
  gcongr
end Q473Plus.Effect
