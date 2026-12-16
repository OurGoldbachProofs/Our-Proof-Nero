import Q473Plus.Surface.AdelicRestriction

namespace Q473Plus.Surface
open scoped commutatorElement

variable {I : Type*}

def selectedPrime (q p : ℕ) : Prop :=
  5 ≤ p ∧ p.Prime ∧ (p : ZMod (2^q-1)) = -1

theorem choosePrimesOn (s : Finset I) (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) :
    ∃ p : I → ℕ, Set.InjOn p (s : Set I) ∧ ∀ i ∈ s, selectedPrime (q i) (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨p,hp,hgood⟩ := ih
    have hd : 4 ≤ (2 : ℕ) ^ q i :=
      Nat.pow_le_pow_right (show 0 < 2 by decide) (hq i)
    haveI : NeZero (2 ^ q i - 1 : ℕ) := ⟨by omega⟩
    obtain ⟨r,hr,prime,modulus⟩ := Nat.forall_exists_prime_gt_and_eq_mod
      (show IsUnit (-1 : ZMod (2^q i-1)) from isUnit_one.neg) (max 4 (t.sup p))
    have fresh (j : I) (hj : j ∈ t) : p j < r :=
      lt_of_le_of_lt ((Finset.le_sup hj).trans (le_max_right _ _)) hr
    refine ⟨Function.update p i r,?_,?_⟩
    · intro j hj k hk he
      simp only [Finset.mem_coe,Finset.mem_insert] at hj hk
      rcases hj with hj | hj <;> rcases hk with hk | hk
      · exact hj.trans hk.symm
      · subst j
        have hn : k ≠ i := fun e => hi (e ▸ hk)
        simp only [Function.update_self,Function.update_of_ne hn] at he
        exact False.elim ((fresh k hk).ne he.symm)
      · subst k
        have hn : j ≠ i := fun e => hi (e ▸ hj)
        simp only [Function.update_self,Function.update_of_ne hn] at he
        exact False.elim ((fresh j hj).ne he)
      · have hj' : j ≠ i := fun e => hi (e ▸ hj)
        have hk' : k ≠ i := fun e => hi (e ▸ hk)
        simp only [Function.update_of_ne hj',Function.update_of_ne hk'] at he
        exact hp hj hk he
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [Function.update_self]
        exact ⟨by omega,prime,modulus⟩
      · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
        exact hgood j hj

/-- The primes are chosen before the local subgroups. The same open restriction
realizes them simultaneously and contains all supported commutators elsewhere. -/
theorem simultaneousPrimes [Fintype I] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    {G : Type*} [Group G] [TopologicalSpace G] {F : ℕ → Type*}
    [∀ p, Group (F p)] [∀ p, TopologicalSpace (F p)]
    (ρ : G →* ∀ p, F p) (cont : Continuous ρ) (image : ρ.range.index = 2) :
    ∃ p : I → ℕ, Function.Injective p ∧ (∀ i, selectedPrime (q i) (p i)) ∧
      ∀ U : ∀ l, Subgroup (F l), (∀ i, IsOpen (U (p i) : Set (F (p i)))) →
      (∀ i (x : U (p i)), ∃ y : U (p i), y^2 = x) →
      ∃ H : Subgroup G, IsOpen (H : Set G) ∧
        (∀ i, H.map ((Pi.evalMonoidHom F (p i)).comp ρ) = U (p i)) ∧
        ∀ l ∉ Set.range p, ∀ x y : F l, ∃ g : H, ρ g.val l = ⁅x,y⁆ := by
  classical
  obtain ⟨p,inj,good⟩ := choosePrimesOn Finset.univ q hq
  refine ⟨p,fun _ _ h => inj (Finset.mem_univ _) (Finset.mem_univ _) h,
    fun i => good i (Finset.mem_univ _),?_⟩
  intro U op square
  let s := Finset.univ.image p
  refine ⟨restrictAt ρ s U,restrictAt_open ρ cont s U ?_,?_,?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
    exact op i
  · intro i
    exact restrictAt_exact ρ image s U (p i) (Finset.mem_image_of_mem p
      (Finset.mem_univ i)) (square i)
  · intro l hl
    apply restrictAt_comm ρ image s U l
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact hl ⟨i,hi⟩


/-- The prescription may be indexed by the original list, including repeated
periods. No subgroup data at any other prime are needed. -/
theorem simultaneousImages [Fintype I] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    {G : Type*} [Group G] [TopologicalSpace G] {F : ℕ → Type*}
    [∀ p, Group (F p)] [∀ p, TopologicalSpace (F p)]
    (ρ : G →* ∀ p, F p) (cont : Continuous ρ) (image : ρ.range.index = 2) :
    ∃ p : I → ℕ, Function.Injective p ∧ (∀ i, selectedPrime (q i) (p i)) ∧
      ∀ V : ∀ i, Subgroup (F (p i)), (∀ i, IsOpen (V i : Set (F (p i)))) →
      (∀ i (x : V i), ∃ y : V i, y^2 = x) →
      ∃ H : Subgroup G, IsOpen (H : Set G) ∧
        (∀ i, H.map ((Pi.evalMonoidHom F (p i)).comp ρ) = V i) ∧
        ∀ l ∉ Set.range p, ∀ x y : F l, ∃ g : H, ρ g.val l = ⁅x,y⁆ := by
  classical
  obtain ⟨p,inj,good,realize⟩ := simultaneousPrimes q hq ρ cont image
  refine ⟨p,inj,good,?_⟩
  intro V op square
  have extend (l : ℕ) : ∃ T : Subgroup (F l), ∀ i, p i = l → HEq T (V i) := by
    by_cases h : l ∈ Set.range p
    · obtain ⟨j,rfl⟩ := h
      refine ⟨V j,?_⟩
      intro i e
      rw [inj e]
    · exact ⟨⊤,fun i e => False.elim (h ⟨i,e⟩)⟩
  choose U hU using extend
  have e (i : I) : U (p i) = V i := eq_of_heq (hU (p i) i rfl)
  have o (i : I) : IsOpen (U (p i) : Set (F (p i))) := by rw [e]; exact op i
  have sq (i : I) : ∀ x : U (p i), ∃ y : U (p i), y^2 = x := by
    rw [e]
    exact square i
  obtain ⟨H,hH,exactImage,away⟩ := realize U o sq
  exact ⟨H,hH,fun i => (exactImage i).trans (e i),away⟩

end Q473Plus.Surface
