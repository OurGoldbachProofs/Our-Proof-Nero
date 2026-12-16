import Q473Plus.Exact.CharacterCyclic
import Q473Plus.Exact.RationalTranspose
namespace Q473Plus.Exact
open Module Matrix
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
noncomputable section
def characterFixed (h : ℕ) : AddSubgroup (N → PadicCharacters p) where
  carrier := {x | ∀ g ∈ Subgroup.derivedSeries H h,
    (fun i => ∑ j, g.val.val i j • x j) = x}
  zero_mem' := by intro g _;ext; simp
  add_mem' := by
    intro x y hx hy g hg
    funext i
    simpa [smul_add,Finset.sum_add_distrib] using
      congrArg₂ (· + ·) (congrFun (hx g hg) i) (congrFun (hy g hg) i)
  neg_mem' := by
    intro x hx g hg
    funext i
    simpa [Finset.sum_neg_distrib] using congrArg Neg.neg (congrFun (hx g hg) i)

def character_fixed_equiv (h : ℕ) :
    characterFixed H h ≃+ (((N → ℤ_[p]) ⧸ integralCoinvariants H h) →ₗ[ℤ_[p]] PadicCharacters p) :=
  fixedQuotientEquiv (integralTranspose H h)
    (Module.piEquiv N ℤ_[p] (PadicCharacters p)).toAddEquiv (characterFixed H h) (by
      intro v
      constructor
      · intro hv z
        exact (integralFixed_iff z.val.val.val v).mp (hv z.val z.property)
      · intro hv z hz
        exact (integralFixed_iff z.val.val v).mpr (hv ⟨z,hz⟩))

theorem character_rank (h : ℕ) [Finite (characterFixed H h)] :
    finrank ℤ_[p] (integralCoinvariants H h) = finrank ℤ_[p] (N → ℤ_[p]) := by
  by_contra hr
  let n := Nat.card (characterFixed H h)
  have hn : 0 < n := Nat.card_pos
  letI : NeZero (p^n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  let E := character_cyclic (p := p) n
  let z := E.symm (1 : ZMod (p^n))
  obtain ⟨f,x,hx⟩ := character_of_rank_ne _ hr z.val
  have kill : n • f = 0 := by
    letI := Finite.of_surjective _ (character_fixed_equiv H h).surjective
    rw [show n = Nat.card (((N → ℤ_[p]) ⧸ integralCoinvariants H h) →ₗ[ℤ_[p]] PadicCharacters p)
      from Nat.card_congr (character_fixed_equiv H h).toEquiv]
    exact card_nsmul_eq_zero'
  have hz : n • z = 0 := by
    apply Subtype.ext
    change n • z.val = 0
    rw [← hx]
    exact DFunLike.congr_fun kill x
  have he := congrArg E hz
  rw [map_nsmul,map_zero,show E z = 1 from E.apply_symm_apply _,nsmul_eq_mul,mul_one,
    ZMod.natCast_eq_zero_iff] at he
  exact (not_lt_of_ge (Nat.le_of_dvd hn he)) (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
theorem character_ordered {m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℤ_[p]))
    (h : ℕ) [Finite (characterFixed G h)] :
    ∃ (b : Basis (Fin m) ℤ_[p] (Fin m → ℤ_[p])) (e : Fin m → ℕ), Monotone e ∧
      integralCoinvariants G h =
        Submodule.span ℤ_[p] (Set.range fun i => (p : ℤ_[p]) ^ e i • b i) ∧
      Nonempty (characterFixed G h ≃+ (∀ i, ZMod (p ^ e i))) := by
  obtain ⟨b,e,he,hs⟩ := orderedSmithBasis _ (character_rank G h)
  refine ⟨b,e,he,hs,⟨(character_fixed_equiv G h).trans ?_⟩⟩
  exact (smithCharacterEquiv (PadicCharacters p) _ b (fun i => (p : ℤ_[p]) ^ e i) hs).trans
    (AddEquiv.piCongrRight fun i => character_cyclic (e i))
end
end Q473Plus.Exact
