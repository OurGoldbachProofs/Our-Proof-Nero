import Mathlib

namespace Q484.Signed

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

/- Lines 3662–3667. For E[p^∞], use no_torsion_of_no_invariants
   on E(Q∞)[p] to supply hp. The p-primary condition is pointwise. -/
theorem primary_invariants_zero (N : Subgroup G) (p : ℕ)
    (hp : ∀ x : M, (∀ n : N, (n : G) • x = x) → p • x = 0 → x = 0)
    (ht : ∀ x : M, ∃ k : ℕ, p ^ k • x = 0)
    (x : M) (hx : ∀ n : N, (n : G) • x = x) : x = 0 := by
  obtain ⟨k, hk⟩ := ht x
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    apply ih
    apply hp
    · intro n
      rw [smul_comm (n : G) (p ^ k), hx]
    · rwa [← mul_smul, ← pow_succ'] 

/- If a crossed homomorphism restricts to a coboundary, the same
   cobounding element works globally. No topological choice is needed. -/
theorem restriction_coboundary (N : Subgroup G) [N.Normal]
    (hinv : ∀ x : M, (∀ n : N, (n : G) • x = x) → x = 0)
    (c : G → M) (hc : ∀ g h, c (g * h) = c g + g • c h)
    (m : M) (hm : ∀ n : N, c n = (n : G) • m - m) :
    ∀ g : G, c g = g • m - m := by
  let d := fun g : G => c g - (g • m - m)
  have hd (g h : G) : d (g * h) = d g + g • d h := by
    dsimp [d]
    rw [hc, mul_smul, smul_sub, smul_sub]
    abel
  have hz (n : N) : d n = 0 := sub_eq_zero.mpr (hm n)
  intro g
  apply sub_eq_zero.mp
  apply hinv (d g)
  intro n
  let t : N := ⟨g⁻¹ * n * (g⁻¹)⁻¹, Subgroup.Normal.conj_mem
    (n : G) n.property g⁻¹⟩
  have he : (n : G) * g = g * (t : G) := by
    change (n : G) * g = g * (g⁻¹ * (n : G) * (g⁻¹)⁻¹)
    group
  have h := congrArg d he
  rwa [hd, hd, hz n, hz t, zero_add, smul_zero, add_zero] at h

def signedCoboundary (G M : Type*) [Group G] [AddCommGroup M]
    [DistribMulAction G M] : M →+ (G → M) where
  toFun m g := g • m - m
  map_zero' := by ext g; simp
  map_add' x y := by ext g; simp only [Pi.add_apply, smul_add]; abel

/- The quotient of all cochains by coboundaries contains H¹.
   S is the subgroup cut out by continuous cocycles and local conditions.
   T includes the Γ-invariance condition. The local input hlocal uses
   signed_local_annihilation and Tate compatibility at p, and preservation
   of the local conditions away from p (lines 3641–3661). -/
theorem signed_selmer_restriction (N : Subgroup G) [N.Normal]
    (hinv : ∀ x : M, (∀ n : N, (n : G) • x = x) → x = 0)
    (S : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range))
    (T : AddSubgroup ((N → M) ⧸ (signedCoboundary N M).range))
    (hc : ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
      ∀ g h, c (g * h) = c g + g • c h)
    (hlocal : ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
      QuotientAddGroup.mk (fun n : N => c n) ∈ T) :
    ∃ r : S →+ T, Function.Injective r ∧
      ∀ (c : G → M) (h : QuotientAddGroup.mk c ∈ S),
        (r ⟨QuotientAddGroup.mk c, h⟩ : (N → M) ⧸ (signedCoboundary N M).range) =
          QuotientAddGroup.mk (fun n : N => c n) := by
  let f : (G → M) →+ (N → M) :=
    { toFun := fun c n => c n
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let F := QuotientAddGroup.map (signedCoboundary G M).range
    (signedCoboundary N M).range f (by
      rintro _ ⟨m, rfl⟩
      exact ⟨m, rfl⟩)
  have ht (x : S) : F x ∈ T := by
    obtain ⟨x, hx⟩ := x
    induction x using QuotientAddGroup.induction_on with
    | _ c => exact hlocal c hx
  let r := (F.comp S.subtype).codRestrict T ht
  refine ⟨r, ?_, fun _ _ => rfl⟩
  intro x y hxy
  have hz : F ((x - y : S) : (G → M) ⧸ (signedCoboundary G M).range) = 0 := by
    have he : r (x - y) = 0 := by rw [map_sub, sub_eq_zero, hxy]
    exact congrArg (fun u : T => u.val) he
  apply sub_eq_zero.mp
  generalize x - y = z at hz ⊢
  obtain ⟨z, h⟩ := z
  apply Subtype.ext
  change z = 0
  change F z = 0 at hz
  induction z using QuotientAddGroup.induction_on with
  | _ c =>
    have hm : f c ∈ (signedCoboundary N M).range :=
      (QuotientAddGroup.eq_zero_iff _).mp hz
    obtain ⟨m, hm⟩ := hm
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨m, funext fun g =>
      (restriction_coboundary N hinv c (hc c h) m
        (fun n => congrFun hm.symm n) g).symm⟩

end Q484.Signed
