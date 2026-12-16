import Q484.Height.WeierstrassKummer

namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section

variable {I A : Type*} [AddCommGroup A]

/-- The adelic Tate module in point coordinates, starting at order ℓ. -/
def adelicTate (I A : Type*) [AddCommGroup A] :
    AddSubgroup (Nat.Primes → ℕ → I → A) where
  carrier := {x | ∀ l i, (l.val • x l 0 i = 0) ∧
    ∀ n, l.val • x l (n+1) i = x l n i}
  zero_mem' := by intro l i; simp
  add_mem' := by
    intro x y hx hy l i
    simp only [Pi.add_apply, smul_add, (hx l i).1, (hy l i).1, add_zero,
      (hx l i).2, (hy l i).2, and_self, implies_true]
  neg_mem' := by
    intro x hx l i
    simp only [Pi.neg_apply, smul_neg, (hx l i).1, (hx l i).2, neg_zero,
      and_self, implies_true]

def adeleProjection (I : Type*) (l : Nat.Primes)
    (basis : killedBy l.val A ≃+ (ZMod l.val × ZMod l.val)) :
    adelicTate I A →+ (I → ZMod l.val × ZMod l.val) where
  toFun x i := basis ⟨x.val l 0 i, (x.property l i).1⟩
  map_zero' := by funext i; exact basis.map_zero
  map_add' x y := by
    funext i
    exact basis.map_add ⟨x.val l 0 i, (x.property l i).1⟩
      ⟨y.val l 0 i, (y.property l i).1⟩

theorem adeleProjection_surjective (l : Nat.Primes)
    (basis : killedBy l.val A ≃+ (ZMod l.val × ZMod l.val))
    (div : Function.Surjective (fun a : A => l.val • a)) :
    Function.Surjective (adeleProjection I l basis) := by
  classical
  intro u
  choose f hf using div
  let t : ℕ → I → A := Nat.rec (fun i => (basis.symm (u i)).val)
    (fun _ y i => f (y i))
  let x : Nat.Primes → ℕ → I → A := fun r => if r = l then t else 0
  have hx : x ∈ adelicTate I A := by
    intro r i
    by_cases hr : r = l
    · subst r
      simp only [x, ite_true]
      exact ⟨(basis.symm (u i)).property, fun n => hf (t n i)⟩
    · simp [x, hr]
  refine ⟨⟨x, hx⟩, ?_⟩
  funext i
  apply basis.symm.injective
  simp only [adeleProjection, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    AddEquiv.symm_apply_apply]
  apply Subtype.ext
  simp [x, t]

variable {K : Type*} [Field K] (E : WeierstrassCurve.Affine K)
  (L : Type*) [Field L] [Algebra K L] [DecidableEq L] [DecidableEq K]

def allTorsionKernel : Subgroup (L ≃ₐ[K] L) :=
  ⨅ n : ℕ, weierstrassKernel E L (n+1)

variable (P : I → E.Point) (q : Nat.Primes → ℕ → I → Point (E.baseChange L))
  (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint E L (P i))
  (step : ∀ l n i, l.val • q l (n+1) i = q l n i)

def adelicDifference (g : allTorsionKernel E L) :
    adelicTate I (Point (E.baseChange L)) := by
  letI := weierstrassAction E L
  refine ⟨fun l n i => g.val • q l n i - q l n i, ?_⟩
  intro l i
  constructor
  · exact divisionDifference_mem l.val _ (q l 0 i) (hq l i)
      (weierstrassBasePoint_fixed E L (P i)) g.val
  · intro n
    change l.val • (Point.map (W' := E) g.val.toAlgHom (q l (n+1) i) -
      q l (n+1) i) = _
    rw [smul_sub, ← map_nsmul, step]
    rfl

theorem adelicTate_killed (x : adelicTate I A) (l : Nat.Primes) (n : ℕ) (i : I) :
    l.val ^ (n+1) • x.val l n i = 0 := by
  induction n with
  | zero => simpa using (x.property l i).1
  | succ n ih => rw [pow_succ, mul_smul, (x.property l i).2, ih]

def adelicKummerMap : Additive (allTorsionKernel E L) →+
    adelicTate I (Point (E.baseChange L)) where
  toFun g := adelicDifference E L P q hq step g.toMul
  map_zero' := by
    let := weierstrassAction E L
    apply Subtype.ext
    funext l n i
    change (1 : L ≃ₐ[K] L) • q l n i - q l n i = 0
    rw [one_smul, sub_self]
  map_add' g h := by
    let := weierstrassAction E L
    apply Subtype.ext
    funext l n i
    let d := adelicDifference E L P q hq step h.toMul
    have hp : 0 < l.val ^ (n+1) := pow_pos l.property.pos _
    have hg : g.toMul.val ∈ weierstrassKernel E L (l.val ^ (n+1)) := by
      simpa only [Nat.sub_add_cancel hp] using
        (Subgroup.mem_iInf.mp g.toMul.property (l.val ^ (n+1) - 1))
    have hf : g.toMul.val • d.val l n i = d.val l n i :=
      hg ⟨_, adelicTate_killed d l n i⟩
    change g.toMul.val • (h.toMul.val • q l n i - q l n i) =
      h.toMul.val • q l n i - q l n i at hf
    change (g.toMul.val * h.toMul.val) • q l n i - q l n i =
      g.toMul.val • q l n i - q l n i + (h.toMul.val • q l n i - q l n i)
    rw [mul_smul, ← hf, smul_sub]
    abel

theorem weierstrassKummer_of_adelic_index (l : Nat.Primes)
    (basis : killedBy l.val (Point (E.baseChange L)) ≃+ (ZMod l.val × ZMod l.val))
    (div : Function.Surjective (fun a : Point (E.baseChange L) => l.val • a))
    (finiteIndex : 0 < (adelicKummerMap E L P q hq step).range.index)
    (large : (adelicKummerMap E L P q hq step).range.index < l.val) :
    Function.Surjective (weierstrassKummer E L l.val basis P (q l 0) (hq l)) := by
  let : Fact l.val.Prime := ⟨l.property⟩
  apply weierstrassKummer_surjective E L l.val basis P (q l 0) (hq l)
    _ (adeleProjection I l basis) (adeleProjection_surjective l basis div)
    finiteIndex le_rfl large
  rintro ⟨a, g, rfl⟩
  have hg : g.toMul.val ∈ weierstrassKernel E L l.val := by
    simpa only [Nat.sub_add_cancel l.property.pos] using
      (Subgroup.mem_iInf.mp g.toMul.property (l.val - 1))
  exact ⟨⟨g.toMul.val, hg⟩, rfl⟩

/-- A choice of a right inverse to each multiplication map supplies
compatible division points at every prime and every depth. -/
theorem exists_weierstrass_division_tower
    (div : ∀ l : Nat.Primes,
      Function.Surjective (fun a : Point (E.baseChange L) => l.val • a)) :
    ∃ t : Nat.Primes → ℕ → I → Point (E.baseChange L),
      (∀ l i, l.val • t l 0 i = weierstrassBasePoint E L (P i)) ∧
      (∀ l n i, l.val • t l (n+1) i = t l n i) := by
  choose f hf using div
  let t : Nat.Primes → ℕ → I → Point (E.baseChange L) := fun l =>
    Nat.rec (fun i => f l (weierstrassBasePoint E L (P i))) (fun _ y i => f l (y i))
  exact ⟨t, fun l i => hf l _, fun l n i => hf l (t l n i)⟩

include hq step in
theorem weierstrass_division_tower_level (l : Nat.Primes) (n : ℕ) (i : I) :
    l.val ^ (n+1) • q l n i = weierstrassBasePoint E L (P i) := by
  induction n with
  | zero => simpa using hq l i
  | succ n ih => rw [pow_succ, mul_smul, step, ih]

/-- The map on the common torsion kernel, and hence its finite index,
is intrinsic to the base points. -/
theorem adelicKummerMap_independent
    (r : Nat.Primes → ℕ → I → Point (E.baseChange L))
    (hr : ∀ l i, l.val • r l 0 i = weierstrassBasePoint E L (P i))
    (rs : ∀ l n i, l.val • r l (n+1) i = r l n i) :
    adelicKummerMap E L P q hq step = adelicKummerMap E L P r hr rs := by
  let := weierstrassAction E L
  apply AddMonoidHom.ext
  intro g
  apply Subtype.ext
  funext l n i
  have ht : q l n i - r l n i ∈ killedBy (l.val ^ (n+1)) (Point (E.baseChange L)) := by
    change l.val ^ (n+1) • (q l n i - r l n i) = 0
    rw [smul_sub, weierstrass_division_tower_level E L P q hq step,
      weierstrass_division_tower_level E L P r hr rs, sub_self]
  have hp : 0 < l.val ^ (n+1) := pow_pos l.property.pos _
  have hg : g.toMul.val ∈ weierstrassKernel E L (l.val ^ (n+1)) := by
    simpa only [Nat.sub_add_cancel hp] using
      (Subgroup.mem_iInf.mp g.toMul.property (l.val ^ (n+1) - 1))
  have hf : g.toMul.val • (q l n i - r l n i) = q l n i - r l n i := hg ⟨_, ht⟩
  rw [smul_sub] at hf
  change g.toMul.val • q l n i - q l n i = g.toMul.val • r l n i - r l n i
  rw [← sub_add_cancel (g.toMul.val • q l n i) (g.toMul.val • r l n i), hf]
  abel

end
end Q484.Height
