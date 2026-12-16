import Q484.Signed.TateLimit
import Q484.Signed.KummerNormalize

namespace Q484.Signed
open scoped TensorProduct

/-- Adjunction of adjacent finite pairings suffices for descent. The Kummer
class at denominator p^n is tested in the same layer, uniformly in j. -/
theorem tateLimitKummer (p : ℕ) [Fact p.Prime]
    {G M J H W L : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
    [AddCommGroup J] [AddCommGroup H] [AddCommGroup W] [AddCommGroup L]
    (N : Subgroup G) (S : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range))
    {U V : ℕ → Type*} [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V n)]
    (up : ∀ n m, n ≤ m → U n →+ U m) (down : ∀ n, V (n+1) →+ V n)
    (proj : ∀ n, J →+ V n) (inc : ∀ n, U n →+ W)
    (f : ∀ n, V n →+ U n →+ ZMod (p ^ n))
    (reflUp : ∀ n u, up n n le_rfl u = u)
    (stepUp : ∀ n m (h : n ≤ m) u,
      up n (m+1) (Nat.le.step h) u = up m (m+1) (Nat.le_succ m) (up n m h u))
    (adj : ∀ n t u, f (n+1) t (up n (n+1) (Nat.le_succ n) u) =
      ↑(p * (f n (down n t) u).val))
    (compat : ∀ n j, down n (proj (n+1) j) = proj n j)
    (coherent : ∀ n m h u, inc m (up n m h u) = inc n u)
    (cover : ∀ x, ∃ n u, inc n u = x)
    (eventual : ∀ n m u v, inc n u = inc m v →
      ∃ k, ∃ hn : n ≤ k, ∃ hm : m ≤ k, up n k hn u = up m k hm v)
    (integral : J → L →+ ℤ_[p]) (loc : (G → M) → H) (locInf : (N → M) → W)
    (kummer : (L ⊗[ℤ] kummerPrimary p) →+ H) (locRes : H →+ W)
    (resK : ∀ n, L →+ U n)
    (hr : ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
      locInf (fun k : N => c k) = locRes (loc c))
    (hfrac : ∀ x n, locRes (kummer (x ⊗ₜ[ℤ] kummerFraction p n)) = inc n (resK n x))
    (hk : ∀ n j x, f n (proj n j) (resK n x) = PadicInt.toZModPow n (integral j x))
    (localCond : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → loc c ∈ kummer.range) :
    ∃ tate : J →+ W →+ AddCircle (1 : ℚ),
      (∀ n j u, tate j (inc n u) = kummerCirclePair p n (f n) (proj n j) u) ∧
      ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
        ∃ (x : L) (n : ℕ), ∀ j,
          tate j (locInf (fun k : N => c k)) = kummerEval p n (integral j x) := by
  have transport (n m : ℕ) (h : n ≤ m) (j : J) (u : U n) :
      kummerCirclePair p m (f m) (proj m j) (up n m h u) =
        kummerCirclePair p n (f n) (proj n j) u := by
    induction h with
    | refl => rw [reflUp]
    | @step m h ih =>
      rw [stepUp n m h, kummerCirclePair_adj p m (f m) (f (m+1))
        (up m (m+1) (Nat.le_succ m)) (down m) (adj m), compat]
      exact ih
  obtain ⟨tate, ht⟩ := tateLimitPairing (V := fun _ => J) up
    (fun _ _ _ => AddMonoidHom.id J) (fun _ => AddMonoidHom.id J) inc
    (fun n => (kummerCirclePair p n (f n)).comp (proj n))
    transport (fun _ _ _ _ => rfl) coherent cover eventual
  have heval : ∀ n j u, tate j (inc n u) = kummerCirclePair p n (f n) (proj n j) u := ht
  refine ⟨tate, heval, ?_⟩
  intro c hc
  obtain ⟨u, hu⟩ := localCond c hc
  obtain ⟨x, n, rfl⟩ := kummerTensorFraction p u
  refine ⟨x, n, fun j => ?_⟩
  rw [hr c hc, ← hu, hfrac, heval]
  change kummerCircle p n (f n (proj n j) (resK n x)) =
    kummerCircle p n (PadicInt.toZModPow n (integral j x))
  rw [hk]

end Q484.Signed
