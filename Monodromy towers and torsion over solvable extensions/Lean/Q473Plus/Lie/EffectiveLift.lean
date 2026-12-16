import Q473Plus.Lie.TermRefutation
import Q473Plus.Lie.TermEval
import Q473Plus.Lie.PadicCut
namespace Q473Plus.Lie.Greenberg
open Term Q473Plus.Cad.Skolem
variable {σ : Type} [Fintype σ] [Encodable σ] {V : Type}
    [CommRing V] [IsDomain V] [ValuationRing V] [HenselianLocalRing V]

theorem precision_spec (mb : SectionTheorem) (F : List (SyntaxPoly σ)) (t : V)
    (ht : t ≠ 0) (hu : ¬ IsUnit t)
    (bounds : ∀ m : ℕ, 0 < m → ¬ t^(m+1) ∣ (m : V))
    (x : σ → V) (deep : ∀ P ∈ F, t^(precision mb F) ∣ valueAt x P) :
    ∃ y : σ → V, (∀ i, t ∣ y i - x i) ∧ ∀ P ∈ F, valueAt y P = 0 := by
  classical
  by_contra no
  let u : ℕ → V := fun n => ((Encodable.decode n : Option σ).map x).getD 0
  let f := TermEval.eval t u
  let v := fun ab : Term × Term => decide (f ab.1 = f ab.2)
  have eq (a b : Term) : v (a,b) = true ↔ f a = f b := by simp [v]
  have hr : Reads v f := by
    refine ⟨eq,?_,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
    intro a b
    rw [eq]
    change f a * TermEval.divide (f a) (f b) = f b ↔ f a ∣ f b
    exact ⟨fun e => ⟨_,e.symm⟩,fun ⟨z,e⟩ => TermEval.divide_spec _ _ z e.symm⟩
  have orig : f ∘ (origin : σ → Term) = x := by
    funext i
    change u (Encodable.encode i) = x i
    simp [u,Encodable.encodek]
  apply bound_spec (system F) (refutation mb F)
  refine ⟨v,?_⟩
  rintro k hk ⟨a,b,c,d,cs,y⟩
  rw [system,Formula.eval_conj,Formula.eval_conj]
  refine ⟨(ringClause_iff v).mpr (TermEval.laws_of_eq t u eq) a b c d,
    TermEval.eval_hs t u eq cs a,(obstruction_iff hr F k y).mpr ?_⟩
  refine ⟨ht,hu,bounds (k+1) (Nat.succ_pos _),?_,?_⟩
  · rw [orig]
    intro P hP
    exact (pow_dvd_pow t (show k ≤ precision mb F from hk.le)).trans (deep P hP)
  · rintro ⟨near,zeroes⟩
    apply no
    refine ⟨f ∘ y,?_,zeroes⟩
    intro i
    rw [← orig]
    exact near i

theorem effective_lift (mb : SectionTheorem) (F : List (SyntaxPoly σ))
    {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (x : σ → ℤ_[p])
    (deep : ∀ P ∈ F, (p : ℤ_[p])^(precision mb F * n) ∣ valueAt x P) :
    ∃ y : σ → ℤ_[p], (∀ i, (p : ℤ_[p])^n ∣ y i - x i) ∧
      ∀ P ∈ F, valueAt y P = 0 := by
  letI : HenselianLocalRing ℤ_[p] := padic_henselian
  obtain ⟨ht,hu,bounds⟩ := padic_cut_conditions (p := p) n hn
  apply precision_spec mb F _ ht hu bounds x
  rw [← pow_mul,mul_comm n]
  exact deep

end Q473Plus.Lie.Greenberg
