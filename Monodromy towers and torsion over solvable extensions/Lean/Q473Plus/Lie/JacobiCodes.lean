import Q473Plus.Lie.Model
namespace Q473Plus.Lie.Grid.Model
open Q473Plus.Effect.Atlas
variable {r : ℕ} {σ R : Type} [CommRing R]
variable (ev : MvPolynomial σ ℤ →+* R)
def sumCode : {n : ℕ} → (Fin n → Formula ℤ σ) → Formula ℤ σ
  | 0, _ => .coeff 0
  | n+1, g => .add (g 0) (sumCode (n := n) (fun i => g i.succ))

theorem ev_sum (g : Fin r → Formula ℤ σ) :
    ev (poly id (sumCode g)) = ∑ i, ev (poly id (g i)) := by
  induction r with
  | zero => simp [sumCode,poly]
  | succ n ih => rw [sumCode,poly,map_add,ih,Fin.sum_univ_succ]

def unitCode (i k : Fin r) : Formula ℤ σ := if i = k then .coeff 1 else .coeff 0
variable (b : Fin r → Fin r → Fin r → Formula ℤ σ)
def prodCode (x y : Fin r → Formula ℤ σ) (k : Fin r) : Formula ℤ σ :=
  sumCode fun i => sumCode fun j => .mul (.mul (b k i j) (x i)) (y j)
noncomputable def vec (x : Fin r → Formula ℤ σ) (k : Fin r) : R := ev (poly id (x k))
noncomputable def op := bracket (fun k i j => ev (poly id (b k i j)))
theorem ev_unit (i : Fin r) : vec ev (unitCode i) = Pi.single i 1 := by
  ext k
  by_cases h : i = k
  · subst k; simp [vec,unitCode,poly]
  · simp [vec,unitCode,poly,h,Ne.symm h,Pi.single_apply]
theorem ev_prod (x y : Fin r → Formula ℤ σ) :
    vec ev (prodCode b x y) = op ev b (vec ev x) (vec ev y) := by
  ext k
  change ev (poly id (prodCode b x y k)) =
    ∑ i, ∑ j, ev (poly id (b k i j)) * vec ev x i * vec ev y j
  simp only [prodCode,ev_sum,poly,map_mul,vec]

def rows (g : Fin r → List (Formula ℤ σ)) := (List.ofFn g).flatten
theorem rows_iff (g : Fin r → List (Formula ℤ σ)) :
    (∀ z ∈ rows g, ev (poly id z) = 0) ↔
    ∀ i, ∀ z ∈ g i, ev (poly id z) = 0 := by
  simp [rows,List.mem_flatten,List.mem_ofFn]
  all_goals aesop

def equations : List (Formula ℤ σ) :=
  rows fun i : Fin r => rows fun j : Fin r =>
    (rows fun k : Fin r => [.add (prodCode b (unitCode i) (unitCode j) k)
      (prodCode b (unitCode j) (unitCode i) k)]) ++
    (rows fun l : Fin r => rows fun k : Fin r =>
      [.sub (prodCode b (unitCode i) (prodCode b (unitCode j) (unitCode l)) k)
        (.add (prodCode b (prodCode b (unitCode i) (unitCode j)) (unitCode l) k)
          (prodCode b (unitCode j) (prodCode b (unitCode i) (unitCode l)) k))])

theorem equations_iff :
    (∀ z ∈ equations b, ev (poly id z) = 0) ↔
    (∀ x y, op ev b x y = -op ev b y x) ∧ (∀ x y z, Jac (op ev b) x y z) := by
  unfold equations
  simp only [rows_iff,List.forall_mem_append,List.forall_mem_singleton,poly,
    map_add,map_sub,sub_eq_zero,add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    constructor
    · apply skew_basis
      intro i j
      have e : vec ev (prodCode b (unitCode i) (unitCode j)) =
          -vec ev (prodCode b (unitCode j) (unitCode i)) := funext (h i j).1
      simpa only [ev_prod,ev_unit] using e
    · apply jac_basis
      intro i j l
      have e : vec ev (prodCode b (unitCode i) (prodCode b (unitCode j) (unitCode l))) =
          vec ev (prodCode b (prodCode b (unitCode i) (unitCode j)) (unitCode l)) +
          vec ev (prodCode b (unitCode j) (prodCode b (unitCode i) (unitCode l))) :=
        funext ((h i j).2 l)
      simpa only [ev_prod,ev_unit,Jac] using e
  · rintro ⟨sk,jac⟩ i j
    constructor
    · intro k
      have e : vec ev (prodCode b (unitCode i) (unitCode j)) =
          -vec ev (prodCode b (unitCode j) (unitCode i)) := by
        simp only [ev_prod]; exact sk _ _
      exact congrFun e k
    · intro l k
      have e : vec ev (prodCode b (unitCode i) (prodCode b (unitCode j) (unitCode l))) =
          vec ev (prodCode b (prodCode b (unitCode i) (unitCode j)) (unitCode l)) +
          vec ev (prodCode b (unitCode j) (prodCode b (unitCode i) (unitCode l))) := by
        simp only [ev_prod]; exact jac _ _ _
      exact congrFun e k
end Q473Plus.Lie.Grid.Model
