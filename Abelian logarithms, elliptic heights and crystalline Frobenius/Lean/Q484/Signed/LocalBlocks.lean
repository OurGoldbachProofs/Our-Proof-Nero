import Q484.Signed.LocalLength

namespace Q484.Signed
open Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The last nonzero vector of a nontrivial nilpotent chain belongs
    both to the kernel and to the image. -/
theorem signed_nilpotent_zero (T : Module.End K V) (hn : IsNilpotent T)
    (hi : Function.Injective ((LinearMap.range T).mkQ.comp (LinearMap.ker T).subtype)) :
    T = 0 := by
  have step (x : V) (h : T (T x) = 0) : T x = 0 := by
    have he : (⟨T x, h⟩ : LinearMap.ker T) = 0 := by
      apply hi
      rw [map_zero]
      change (LinearMap.range T).mkQ (T x) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩
    exact congrArg Subtype.val he
  obtain ⟨n, hn⟩ := hn
  have aux (m : ℕ) (x : V) (hx : (T ^ m) x = 0) : T x = 0 := by
    induction m generalizing x with
    | zero =>
      have he : x = 0 := by simpa using hx
      rw [he, map_zero]
    | succ m ih =>
      apply step
      apply ih (T x)
      rw [pow_succ] at hx
      exact hx
  ext x
  exact aux n x (by rw [hn]; rfl)

theorem signed_blocks_le_one (e : ι → ℕ) (b : Basis (Σ i, Fin (e i)) K V)
    (T : Module.End K V) (hT : T = 0)
    (hs : ∀ i (j : ℕ) (hj : j + 1 < e i),
      T (b ⟨i, ⟨j, by omega⟩⟩) = b ⟨i, ⟨j+1,hj⟩⟩) :
    ∀ i, e i ≤ 1 := by
  intro i
  by_contra! hi
  have he := hs i 0 hi
  rw [hT, LinearMap.zero_apply] at he
  exact b.ne_zero _ he.symm

noncomputable def localBlocksBasis [Fintype ι] (e : ι → ℕ)
    (E : V ≃ₗ[K] ((Σ i, Fin (e i)) → K)) : Basis (Σ i, Fin (e i)) K V := by
  classical
  exact (Pi.basisFun K (Σ i, Fin (e i))).map E.symm

/-- The coordinates of Xv in each elementary block are the coordinates
    of v shifted one place toward higher powers, with zero at the start. -/
noncomputable def localBlockShift (K : Type*) [Field K] (e : ι → ℕ) :
    Module.End K ((Σ i, Fin (e i)) → K) where
  toFun x s := if h : s.2.val = 0 then 0 else
    x ⟨s.1, ⟨s.2.val - 1, by have := s.2.isLt; omega⟩⟩
  map_add' x y := by funext s; simp only [Pi.add_apply]; split <;> simp
  map_smul' c x := by funext s; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp

theorem localBlockShift_nilpotent [Fintype ι] (e : ι → ℕ) :
    IsNilpotent (localBlockShift K e) := by
  let T := localBlockShift K e
  have h (n : ℕ) (s : Σ i, Fin (e i)) (hs : s.2.val < n)
      (x : (Σ i, Fin (e i)) → K) : (T ^ n) x s = 0 := by
    induction n generalizing s with
    | zero => omega
    | succ n ih =>
      rw [pow_succ']
      change (if h : s.2.val = 0 then 0 else
        (T ^ n) x ⟨s.1, ⟨s.2.val - 1, by have := s.2.isLt; omega⟩⟩) = 0
      split
      · rfl
      · apply ih
        change s.2.val - 1 < n
        omega
  refine ⟨∑ i, e i, ?_⟩
  apply LinearMap.ext
  intro x
  funext s
  exact h _ s (s.2.isLt.trans_le (Finset.single_le_sum (f := e)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ s.1))) x

theorem localBlocks_zero [Fintype ι] (e : ι → ℕ)
    (E : V ≃ₗ[K] ((Σ i, Fin (e i)) → K)) (T : Module.End K V)
    (he : ∀ x, E (T x) = localBlockShift K e (E x))
    (hi : Function.Injective ((LinearMap.range T).mkQ.comp (LinearMap.ker T).subtype)) :
    T = 0 ∧ ∀ i, e i ≤ 1 := by
  obtain ⟨n,hn⟩ := localBlockShift_nilpotent (K := K) e
  have hpow (m : ℕ) (x : V) : E ((T^m) x) = (localBlockShift K e ^ m) (E x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ']
      change E (T ((T^m) x)) = localBlockShift K e ((localBlockShift K e ^ m) (E x))
      rw [he, ih]
  have hT : T = 0 := by
    apply signed_nilpotent_zero T _ hi
    refine ⟨n, ?_⟩
    apply LinearMap.ext
    intro x
    apply E.injective
    rw [hpow, hn, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  refine ⟨hT, ?_⟩
  intro i
  by_contra! h
  obtain ⟨x,hx⟩ := E.surjective (fun _ => 1)
  have hz := he x
  rw [hT, LinearMap.zero_apply, map_zero, hx] at hz
  have hc := congrFun hz (⟨i,⟨1,h⟩⟩ : Σ i, Fin (e i))
  simpa [localBlockShift] using hc

end Q484.Signed
