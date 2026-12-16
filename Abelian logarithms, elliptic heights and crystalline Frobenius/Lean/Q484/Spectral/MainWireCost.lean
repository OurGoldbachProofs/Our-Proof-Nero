import Q484.Spectral.ActualStep

namespace Q484.Spectral
noncomputable section
open scoped Classical
open Real

variable {C H : Type}

/-- Sitewise identification with the horizontal and inclined edge spaces.
Each edge has a one-dimensional factor at either unused site. -/
def mainSplit (C H : Type) : ∀ i, mainSource C H i ≃
    (mainSource C Unit i × mainSource Unit H i)
  | (false,false) => (Equiv.prodPUnit C).symm
  | (false,true) => (Equiv.punitProd H).symm
  | (true,false) => (Equiv.punitProd H).symm
  | (true,true) => (Equiv.prodPUnit C).symm

def mainEdgeProduct (T : FourTensor (mainSource C Unit))
    (V : FourTensor (mainSource Unit H)) : FourTensor (mainSource C H) :=
  fun y => T (fun i => (mainSplit C H i (y i)).1) *
    V (fun i => (mainSplit C H i (y i)).2)

def mainHorizontal [Fintype C] : FourTensor (mainSource C Unit) :=
  fun y => ∑ a : C, if y = mainBasis a () then 1 else 0

def mainInclined [Fintype H] : FourTensor (mainSource Unit H) :=
  fun y => ∑ k : H, if y = mainBasis () k then 1 else 0

theorem mainSplitBasis (y : ∀ i, mainSource C H i) (a : C) (k : H) :
    y = mainBasis a k ↔
      (fun i => (mainSplit C H i (y i)).1) = mainBasis a () ∧
      (fun i => (mainSplit C H i (y i)).2) = mainBasis () k := by
  constructor
  · rintro rfl
    constructor <;> funext i <;> rcases i with ⟨b,d⟩ <;> cases b <;> cases d <;> rfl
  · rintro ⟨hl,hr⟩
    funext i
    apply (mainSplit C H i).injective
    refine Prod.ext ?_ ?_
    · exact (congrFun hl i).trans (by rcases i with ⟨b,d⟩; cases b <;> cases d <;> rfl)
    · exact (congrFun hr i).trans (by rcases i with ⟨b,d⟩; cases b <;> cases d <;> rfl)

variable [Fintype C] [Fintype H]

theorem mainWires_product :
    (mainWires : FourTensor (mainSource C H)) = mainEdgeProduct mainHorizontal mainInclined := by
  funext y
  unfold mainWires mainEdgeProduct mainHorizontal mainInclined
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mainSplitBasis y a k, ite_mul, one_mul, zero_mul, ite_and]

/- Lines 4842–4846. The three spectral inputs are tensor multiplicativity
   under the sitewise identification and the two single-edge estimates. -/
theorem mainWireCost (σ : FourTensor (mainSource C H) → ℝ)
    (σC : FourTensor (mainSource C Unit) → ℝ) (σH : FourTensor (mainSource Unit H) → ℝ)
    (a u ℓ c h : ℝ) (mul : ∀ T V, σ (mainEdgeProduct T V) = σC T * σH V)
    (hC : σC mainHorizontal ≤ exp (u*c*log 2/a))
    (hH : σH mainInclined ≤ exp (ℓ*h*log 2/a)) (hn : 0 ≤ σH mainInclined) :
    σ mainWires ≤ exp ((u*c+ℓ*h)*log 2/a) := by
  rw [mainWires_product, mul, add_mul, add_div, Real.exp_add]
  exact mul_le_mul hC hH hn (Real.exp_pos _).le

end
end Q484.Spectral
