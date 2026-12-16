import Q484.Height.DualEvaluation

namespace Q484.Height

variable {M T A Q : Type*} [AddCommGroup M] [AddCommGroup T] [AddCommGroup A]
  (i : M →+ T) (p : T →+ A) (inj : Function.Injective i)
  (exactness : ∀ y, p y = 0 → ∃ z, i z = y)
  (s : Q → A →+ T) (split : ∀ q a, p (s q a) = a)

include exactness split in
private theorem rigidResidual (y : T) (q : Q) : ∃ z, i z = y - s q (p y) := by
  apply exactness
  rw [map_sub, split, sub_self]

noncomputable def rigidValue : T →+ (Q → M) where
  toFun y q := Classical.choose (rigidResidual i p exactness s split y q)
  map_zero' := by
    funext q
    apply inj
    exact (Classical.choose_spec (rigidResidual i p exactness s split 0 q)).trans
      (by simp)
  map_add' y w := by
    funext q
    apply inj
    rw [Classical.choose_spec (rigidResidual i p exactness s split (y + w) q),
      Pi.add_apply, map_add i,
      Classical.choose_spec (rigidResidual i p exactness s split y q),
      Classical.choose_spec (rigidResidual i p exactness s split w q),
      map_add p, map_add (s q)]
    abel

theorem rigidValue_spec (y : T) (q : Q) :
    i (rigidValue i p inj exactness s split y q) = y - s q (p y) :=
  Classical.choose_spec (rigidResidual i p exactness s split y q)

theorem rigidValue_shift (q r : Q) (d : A → M)
    (changeSection : ∀ a, s r a - s q a = i (d a)) (y : T) :
    rigidValue i p inj exactness s split y r =
      rigidValue i p inj exactness s split y q - d (p y) := by
  apply inj
  rw [map_sub, rigidValue_spec, rigidValue_spec, ← changeSection]
  abel

theorem rigidValue_equivariant (σ : T →+ T) (fixed : ∀ z, σ (i z) = i z)
    (base : ∀ y, p (σ y) = p y) (q r : Q)
    (transport : ∀ a, σ (s q a) = s r a) (y : T) :
    rigidValue i p inj exactness s split (σ y) r =
      rigidValue i p inj exactness s split y q := by
  apply inj
  rw [← fixed (rigidValue i p inj exactness s split y q), rigidValue_spec,
    rigidValue_spec, map_sub, transport, base]

theorem rigidValue_action [AddCommGroup Q] (σ : T →+ T) (τ : Q → Q)
    (fixed : ∀ z, σ (i z) = i z) (base : ∀ y, p (σ y) = p y)
    (transport : ∀ q a, σ (s q a) = s (τ q) a)
    (e : A → Q → M) (shift : ∀ q t a, s (q + t) a - s q a = i (e a t))
    (q : Q) (y : T) :
    rigidValue i p inj exactness s split (σ y) q =
      rigidValue i p inj exactness s split y q + e (p y) (τ q - q) := by
  have h := rigidValue_shift i p inj exactness s split q (τ q)
    (fun a => e a (τ q - q)) (by
      intro a
      simpa only [show q + (τ q - q) = τ q by abel] using shift q (τ q - q) a) (σ y)
  rw [rigidValue_equivariant i p inj exactness s split σ fixed base q (τ q)
    (transport q), base] at h
  exact (eq_sub_iff_add_eq.mp h).symm

section Dual
variable {L B U : Type} [Field L] [AddCommGroup B] [AddCommGroup U]
    (N : ℕ) [Fact N.Prime]
    (root : killedBy N (Additive Lˣ) ≃+ ZMod N)
    (basis : killedBy N B ≃+ (ZMod N × ZMod N))
    (e : killedBy N B →+ (killedBy N B →+ killedBy N (Additive Lˣ)))
    (inc : killedBy N (Additive Lˣ) →+ U) (pr : U →+ killedBy N B)
    (mono : Function.Injective inc)
    (ker : ∀ y, pr y = 0 → ∃ z, inc z = y)
    (sec : B → killedBy N B →+ U) (right : ∀ q a, pr (sec q a) = a)

theorem rigidDual_shift (σ : U →+ U) (fixed : ∀ z, σ (inc z) = inc z)
    (base : ∀ y, pr (σ y) = pr y) (q r : B)
    (transport : ∀ a, σ (sec q a) = sec r a)
    (shift : ∀ (t : killedBy N B) a, sec (q + t.val) a - sec q a = inc (e a t))
    (u : ZMod N × ZMod N) (diff : r - q = (basis.symm u).val) (y : U) :
    dualEvaluation N root basis e pr (-(rigidValue inc pr mono ker sec right)) q (σ y) (1,u) =
      dualEvaluation N root basis e pr (-(rigidValue inc pr mono ker sec right)) q y (1,0) := by
  apply dualEvaluation_shift N root basis e pr _ q y (σ y) r u diff
  · intro t
    simp only [AddMonoidHom.neg_apply, Pi.neg_apply]
    rw [rigidValue_shift inc pr mono ker sec right q (q + t.val) (fun a => e a t)
      (shift t)]
    abel
  · simp only [AddMonoidHom.neg_apply, Pi.neg_apply]
    rw [rigidValue_equivariant inc pr mono ker sec right σ fixed base q r transport]
end Dual

end Q484.Height
