import Q484.CrystalFull.ManyAction
import Q484.CrystalFull.ManyTate

namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Crystal MvPolynomial
attribute [local instance] primeFact
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)

/-- Transposition converts left action on torsion columns to the
coefficient action on the column labels of the ordered tensor. -/
def tateTensor (p : Nat.Primes) (g : L ≃ₐ[K] L) {h : ℕ}
    (x : Words σ h → ZMod p.val) (i : Words σ h) : ZMod p.val :=
  ∑ l, wordBlock (fun t => (reducedPair d p t g).val.transpose) i l * x l

def GoodPlace (p : Nat.Primes) :=
  ∀ (s : σ) (z : Fin 5 → ZMod p.val),
    Isolated (reducedPair d p) s (fiveShears z)

theorem stable_word {h : ℕ} {J : Type} (v : J → Words σ h → ℤ)
    (p : Nat.Primes) (hp : GoodPlace d p)
    (stable : ∀ (g : L ≃ₐ[K] L) (j : J), tateTensor d p g (fun i => (v j i : ZMod p.val)) ∈
      Submodule.span (ZMod p.val) (Set.range (fun j i => (v j i : ZMod p.val))))
    (s : σ) (z : Fin 5 → ℤ) (j : J) :
    ∃ c : J →₀ ZMod p.val, ∀ i : Words σ h,
      (∑ l, (wordBlock (R := ℤ) (oneFactor s (intWord z)) i l : ZMod p.val) * (v j l : ZMod p.val)) =
        ∑ t ∈ c.support, c t * (v t i : ZMod p.val) := by
  let A := fiveShears (fun k => (z k : ZMod p.val))
  obtain ⟨y,hy⟩ := fiveShears_surj A.transpose
    (by rw [Matrix.det_transpose]; exact fiveShears_det _)
  obtain ⟨g,hg,he⟩ := hp s y
  have eq : (fun t => (reducedPair d p t g).val.transpose) = oneFactor s A := by
    funext t
    unfold oneFactor
    split
    · rename_i ht
      subst t
      rw [hg,hy,Matrix.transpose_transpose]
    · rename_i ht
      rw [he t ht]
      exact Matrix.transpose_one
  have hm := stable g j
  rw [← Finsupp.range_linearCombination] at hm
  obtain ⟨c,hc⟩ := hm
  refine ⟨c,fun i => ?_⟩
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,tateTensor,eq,block_cast,A] using congrFun hc.symm i

structure StoppedLattice (P : Nat.Primes → Prop) (h : ℕ) (R : Form σ h) (z : σ → Fin 5 → ℤ) where
  J : Type
  D : Type
  F : Frame ℂ
  hF : F.det ≠ 0
  v : J → Words σ h → ℤ
  a : D → Words σ h → ℤ
  initial : pairColumn h F (fun _ : σ => F) ∈
    Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ)))
  kill : ∀ j, R (fun i => (v j i : ℂ)) = 0
  eqs : ∀ y, y ∈ Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ))) ↔
    ∀ t, ∑ i, (a t i : ℂ) * y i = 0
  S : Finset ℕ
  prime : ∀ r ∈ S, Nat.Prime r
  good : ∀ r, ∀ hr : r ∈ S, P ⟨r,prime r hr⟩
  stable : ∀ r, ∀ hr : r ∈ S, ∀ (g : L ≃ₐ[K] L) (j : J),
    tateTensor d ⟨r,prime r hr⟩ g (fun i => (v j i : ZMod r)) ∈
      Submodule.span (ZMod r) (Set.range (fun j i => (v j i : ZMod r)))
  small : ∀ s t j, |∑ i, a t i * (∑ l, wordBlock (R := ℤ) (oneFactor s (intWord (z s))) i l * v j l)| <
    (2 : ℤ) ^ S.card

def finite_of_lattice {h : ℕ} {R : Form σ h} {z : σ → Fin 5 → ℤ}
    {p : MvPolynomial (Empty ⊕ Slots σ) ℚ}
    (read : ∀ (F : Frame ℂ) (A : σ → Frame ℂ), F.det ≠ 0 → R (pairColumn h F A) =
        F.det ^ h * aeval (manyEntries Empty.elim (fun i => F⁻¹ * A i)) p)
    (M : StoppedLattice d (GoodPlace d) h R z) : ManyFiniteData σ p z where
  I := Words σ h
  J := M.J
  D := M.D
  X := Submodule.span ℂ (Set.range (fun j i => (M.v j i : ℂ)))
  F := M.F
  hF := M.hF
  h := h
  column := pairColumn h M.F
  initial := M.initial
  readout := R
  killed := by
    have hker : Submodule.span ℂ (Set.range (fun j i => (M.v j i : ℂ))) ≤ LinearMap.ker R := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact M.kill j
    exact fun y hy => hker hy
  read := fun A => read M.F A M.hF
  v := M.v
  a := M.a
  T := fun s => wordBlock (R := ℤ) (oneFactor s (intWord (z s)))
  S := fun _ => M.S
  prime := fun _ => M.prime
  gen := rfl
  eqs := M.eqs
  action := fun A s => word_action h M.F A s (z s)
  stable := fun s r hr => stable_word d M.v ⟨r,M.prime r hr⟩ (M.good r hr) (M.stable r hr) s (z s)
  small := M.small

end
end Q484.CrystalFull


