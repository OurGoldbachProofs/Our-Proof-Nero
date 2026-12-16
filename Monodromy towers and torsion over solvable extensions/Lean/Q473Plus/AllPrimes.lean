import Q473Plus.UniformSpectrum
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety
variable {g d : ℕ}

theorem off_support_spectrum (i : Member g d) (p : ℕ)
    (kill : ∀ x : SolTorsion i.variety, p • x = 0 → x = 0)
    {n : ℕ} (hn : 1 ≤ n) : SpectrumBound i p n := by
  have killpow (k : ℕ) (x : SolTorsion i.variety) (hx : (p^k) • x = 0) : x = 0 := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ',mul_smul] at hx
      exact ih (kill _ hx)
  refine ⟨fun _ _ => 0,fun _ => 0,fun _ _ => 0,1,one_pos,hn,fun _ _ => rfl,
    fun _ _ _ _ => le_rfl,fun _ => ⟨le_rfl,by simpa using hn⟩,?_⟩
  intro h _
  haveI : Subsingleton (PrimaryTower i.variety p h) := by
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨k,hk⟩ := x.val.property
    exact Subtype.ext (Subtype.ext (killpow k _ hk))
  refine ⟨?_,fun j => by simp⟩
  letI : Subsingleton (ZMod (p ^ (0 : ℕ))) := by rw [pow_zero]; infer_instance
  exact ⟨{ toFun := fun _ => 0, invFun := fun _ => 0,
           left_inv := fun _ => Subsingleton.elim _ _,
           right_inv := fun _ => Subsingleton.elim _ _,
           map_add' := fun _ _ => Subsingleton.elim _ _ }⟩

theorem uniform_spectrum (fin : FilteredFiniteness g d) (ps : PrimeClaim g d)
    (law : ∀ i : Member g d, ∀ p : ℕ, p.Prime → LocalSpectrum i.variety p) :
    ∃ n, ∀ i : Member g d, ∀ p : ℕ, p.Prime → SpectrumBound i p n := by
  obtain ⟨S,hp,hs⟩ := ps
  obtain ⟨n,hn⟩ := uniform_spectrum_on_support fin S (fun i p h => law i p (hp p h))
  refine ⟨n+1,fun i p h => ?_⟩
  by_cases hm : p ∈ S
  · exact (hn i p hm).transfer (Nat.le_succ n) ⟨AddEquiv.refl _,fun _ _ => Iff.rfl⟩
  · apply off_support_spectrum i p _ (Nat.succ_pos _)
    intro x hx
    exact Subtype.ext (hs i.K i.variety i.dimension i.degree i.nonCM p h hm x.val
      x.property (congrArg Subtype.val hx))

end Q473Plus

