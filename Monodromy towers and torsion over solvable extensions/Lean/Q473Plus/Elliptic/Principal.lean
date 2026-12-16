import Q473Plus.Elliptic.FiniteTower

noncomputable section
namespace Q473Plus.Elliptic.Theta
open Q473Plus.Exact Matrix Filter
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
variable {p : ℕ} [Fact p.Prime]

theorem principal_unit (z : ℤ_[p]) : IsUnit (1 + (p : ℤ_[p])*z) := by
  have h : PadicInt.toZMod (1 + (p : ℤ_[p])*z) ≠ 0 := by simp
  rw [Ne,← RingHom.mem_ker,PadicInt.ker_toZMod] at h
  exact Classical.byContradiction h

theorem principal_tower {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (E : LayerCoordinates p (Fin 2) A.Points) [∀ n, Finite (PrimaryTower A p n)]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[p]))
    (ident : H = (LayerCoordinates.representation (Gal K) E).range)
    (N : ℕ) (det : ∀ g, (dual H N g).det = 1)
    (near : ∀ g, ∃ X : Matrix (Fin 2) (Fin 2) ℤ_[p],
      dual H N g = 1 + (4 * (p : ℤ_[p])) • X) :
    (∃ (a : ℕ → Fin 2 → ℕ) (r : Fin 2 → ℚ) (b : Fin 2 → ℕ → ℚ),
      (∀ j, Monotone (a j)) ∧ (∀ i, Function.Periodic (b i) 2) ∧
      ∀ᶠ j in atTop, Nonempty (PrimaryTower A p j ≃+ (∀ i, ZMod (p ^ a j i))) ∧
        ∀ i, (a j i : ℚ) = r i * 2^j + b i j) ∧
    Two (fun j => Real.log (Nat.card (PrimaryTower A p j))) := by
  choose X hX using near
  let c := fun g => (p : ℤ_[p]) * (X g 0 0 + X g 1 1)
  let y := fun g => (X g 0 0 - X g 1 1, 2 * X g 0 1, 2 * X g 1 0)
  let x := fun g => (p : ℤ_[p]) • y g
  let a := fun g => 1 + 2*c g
  have form (g) : dualHom H N g = rep (a g) (x g) := by
    change dual H N g = _
    rw [hX]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [a,c,x,y,rep,scalarPlus,matrix] <;> ring
  have unit (g) : IsUnit (a g) := by
    unfold a c
    rw [mul_left_comm (2 : ℤ_[p]) (p : ℤ_[p])]
    exact principal_unit _
  let C := chartOf (dualHom H N) a x unit det form
  have hu (g) : IsUnit (1+c g) := principal_unit _
  apply finiteTower A E H ident N C c (fun g => (hu g).unit)
    (fun g => (hu g).unit_spec) form det
  have inside : moduleOf C ⊤ ≤ times (p : ℤ_[p]) ⊤ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,_,rfl⟩
    exact mem_times.mpr ⟨y g,trivial,rfl⟩
  intro v hv w _
  obtain ⟨z,_,rfl⟩ := mem_times.mp (inside hv)
  exact ⟨2 * pairing z w, by simp [pairing]; ring⟩

end Q473Plus.Elliptic.Theta
