import Q473Plus.Lie.Word
import Q473Plus.Exact.Series
import Q473Plus.Exact.ClosedBracket

namespace Q473Plus.Exact
open Q473Plus.Lie
open scoped commutatorElement

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (b : V →ₗ[R] V →ₗ[R] V)

theorem nestedScalar (a : R) (x y z : V) (u v : List V) :
    nested b x y (u ++ (a • z) :: v) = a • nested b x y (u ++ z :: v) := by
  induction u with
  | nil => simp [nested,map_smul,LinearMap.smul_apply]
  | cons w ws ih => simp only [List.cons_append,nested,ih,map_smul]

theorem nestedFirst (a : R) (x y : V) (u : List V) :
    nested b (a • x) y u = a • nested b x y u := by
  induction u with
  | nil => simp [nested,map_smul,LinearMap.smul_apply]
  | cons w ws ih => simp only [nested,ih,map_smul]

theorem nestedSecond (a : R) (x y : V) (u : List V) :
    nested b x (a • y) u = a • nested b x y u := by
  induction u with
  | nil => simp [nested,map_smul]
  | cons w ws ih => simp only [nested,ih,map_smul]

variable (p : ℕ) [Fact p.Prime] (L : Submodule R V)

def higherWord (a : ℕ) (z : V) : Prop :=
  ∃ x ∈ L, ∃ y ∈ L, ∃ zs : List V, (∀ v ∈ zs, v ∈ L) ∧
    ∃ (m : List ℕ) (j k d : ℕ), m.sum = j ∧ zs.length+2 = j ∧ 0 < k ∧ k ≤ j ∧
      3 ≤ j ∧ d = j*k*(m.map Nat.factorial).prod ∧
      (d : R) • z = (p : R)^a • nested b x y zs

variable [TopologicalSpace V] [IsTopologicalAddGroup V]
    (jac : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))
    (power : ∀ x ∈ L, ∀ y ∈ L, b x y ∈ scaled (p : R) 12 L)
    (factor : ∀ d : ℕ, 0 < d → ∃ u : Rˣ, (d : R) = (p : R)^(multiplicity p d) * (u : R))
    (inj : ∀ k : ℕ, Function.Injective fun z : V => (p : R)^k • z)

include jac power factor inj in
theorem wordSeries {I : Type*} (a : ℕ) (f : I → V) (x : V)
    (closed : IsClosed (scaled (p : R) (a+1) (layer b L 1) : Set V))
    (sum : HasSum f x) (terms : ∀ i, higherWord b p L a (f i)) :
    x ∈ scaled (p : R) (a+1) (layer b L 1) := by
  have mem (i : I) : f i ∈ scaled (p : R) (a+1) (layer b L 1) := by
    obtain ⟨v,hv,w,hw,zs,hzs,m,j,k,d,hj,hdeg,hk,hkj,h,hd,term⟩ := terms i
    have prodPos : 0 < (m.map Nat.factorial).prod := by
      clear hj hd
      induction m with
      | nil => simp
      | cons n m ih =>
        simp only [List.map_cons,List.prod_cons]
        exact Nat.mul_pos (Nat.factorial_pos n) ih
    obtain ⟨u,hu⟩ := factor d (by rw [hd]; positivity)
    exact scaled_anti _ _ (show a+1 ≤ a+j by omega)
      (word_depth p b L jac power hv hw zs hzs m hj hdeg hk hkj h hd u hu (inj _) _ term)
  apply closed.mem_of_tendsto sum
  exact Filter.Eventually.of_forall fun s =>
    (scaled (p : R) (a+1) (layer b L 1)).sum_mem (fun i _ => mem i)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

include jac power factor inj in
theorem derivedFromWords {I : Type*} (log : G → V) (H : Subgroup G)
    (hL : Submodule.span R (log '' (H : Set G)) = L)
    (small : (p : R) ∈ Ring.jacobson R)
    (cont : Continuous log) (unit : log 1 = 0) (inv : ∀ x, log x⁻¹ = -log x)
    (closed : IsClosed (layer b L 1 : Set V)) (fg : (layer b L 1).FG)
    (deep : IsClosed (scaled (p : R) 1 (layer b L 1) : Set V))
    (prod : ∀ x y, log x ∈ layer b L 1 → log y ∈ layer b L 1 →
      log (x*y) - (log x + log y) ∈ layer b L 1)
    (comm : ∀ x ∈ H, ∀ y ∈ H, ∃ f : I → V,
      HasSum f (log ⁅x,y⁆ - b (log x) (log y)) ∧ ∀ i, higherWord b p L 0 (f i)) :
    Submodule.span R (log '' ((⁅H,H⁆ : Subgroup G).topologicalClosure : Set G)) =
      layer b L 1 := by
  refine closedDerivedBracket b log H (Ring.jacobson R) le_rfl cont unit inv _ ?_
    closed fg prod ?_
  · rw [hL]
    rfl
  · intro x hx y hy
    obtain ⟨f,hs,ht⟩ := comm x hx y hy
    obtain ⟨v,hv,he⟩ := wordSeries b p L jac power factor inj 0 f _ deep hs ht
    change (p : R) ^ (0+1) • v = _ at he
    rw [pow_one] at he
    have hm := Submodule.smul_mem_smul small hv
    rw [he] at hm
    simpa only [neg_sub] using (Ring.jacobson R • layer b L 1).neg_mem hm

end Q473Plus.Exact
