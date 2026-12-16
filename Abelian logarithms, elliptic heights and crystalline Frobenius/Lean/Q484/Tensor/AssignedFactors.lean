import Q484.Tensor.AssignedChain
import Q484.Upper.FactorData
import Q484.Upper.WeightedEval

namespace Q484.Tensor
open Q484.Upper Q484.Spectral Q484.Criterion Polynomial
open scoped Matrix.Norms.Operator
noncomputable section

variable {Ω I H κ : Type} [Fintype Ω] [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H] [Fintype κ] [DecidableEq κ]
  {s d t A ρ : ℕ}

private def pairedSteps (U V : ℕ → Matrix κ κ ℂ) (n : ℕ) :=
  (List.range n).reverse.map (fun k => (U k,V k))

private theorem pairedProducts (U V : ℕ → Matrix κ κ ℂ) (n : ℕ) :
    ((pairedSteps U V n).map Prod.fst).prod = gaugeProduct U n ∧
    ((pairedSteps U V n).map Prod.snd).prod = gaugeProduct V n := by
  induction n with
  | zero => simp [pairedSteps,gaugeProduct]
  | succ n ih =>
    have h : pairedSteps U V (n+1) = (U n,V n) :: pairedSteps U V n := by
      simp [pairedSteps,List.range_succ]
    simp only [h,List.map_cons,List.prod_cons,ih.1,ih.2,gaugeProduct,and_self]

def assignedRow (L : Matrix (EndIndex s d) κ GaussianInt[X]) (l : ℕ)
    (x : Entry s d) : Matrix Unit κ ℂ :=
  Matrix.of fun _ j => gaussianEval gaussianPlus l 2 (L (x.1 2,x.2 1) j)

def assignedCol (R : Matrix κ (EndIndex s d) GaussianInt[X]) (r : ℕ)
    (x : Entry s d) : Matrix κ Unit ℂ :=
  Matrix.of fun j _ => gaussianEval gaussianPlus r 2 (R j (x.1 1,x.2 0))

set_option maxHeartbeats 2400000 in
def assignedFactors
    (c : Ω → Fin s → Fin 2 → Fin A → Matrix H H GaussianInt[X])
    (P : Ω → Fin s → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
    (Q : Ω → Fin s → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
    (L : Ω → Matrix (EndIndex s d) (Fin A × (I × H)) GaussianInt[X])
    (R : Ω → Matrix (Fin A × (I × H)) (EndIndex s d) GaussianInt[X])
    (q : Ω → GaussianInt[X]) (l m r : Ω → ℕ) (N b bits : ℕ)
    (T : Ω → Entry s d → ℂ) (weight : Ω → ℂ)
    (left : Ω → Entry s d → Matrix Unit (Fin A × (I × H)) ℂ)
    (right : Ω → Entry s d → Matrix (Fin A × (I × H)) Unit ℂ)
    (U : Ω → Entry s d → ℕ → Matrix (Fin A × (I × H)) (Fin A × (I × H)) ℂ)
    (M B prec D E lossExp err a δ radius mass : ℝ) :
    let S := fun i => assignedStation (c i) (P i) (Q i)
    let V := fun i (x : Entry s d) k => (S i (x.1 0) k).map (gaussianEval gaussianPlus (m i) 2)
    let Z := fun i => evaluatedEntry (S i) (L i) (R i) (l i) (m i) (r i)
    let p := fun j : ChainEntries s d t => ∑ i, assignedChain (c i) (P i) (Q i) (q i) (L i) (R i) j
    let w := fun i => gaussianEval gaussianPlus N 2 (q i) * (2 : ℂ) ^ (t*(l i+s*m i+r i))
    0 ≤ M → 0 ≤ prec → (∀ i, arrayNorm (T i) + 1 ≤ B) →
    (Fintype.card Ω : ℝ) ≤ (2 : ℝ)^D → (t : ℝ)*B^(t-1) ≤ (2 : ℝ)^E →
    (∀ i j, T i j = (left i j * (gaugeProduct (U i j) s * right i j)) () ()) →
    (∀ i j, ‖left i j‖ ≤ M) → 0 ≤ a →
    (Fintype.card (Fin A × (I × H)) : ℝ)*a ≤ (2 : ℝ)^(-(bits : ℝ)) →
    a ≤ (2 : ℝ)^(-(bits : ℝ)) →
    (∀ i j u v, ‖left i j u v - assignedRow (L i) (l i) j u v‖ ≤ a) →
    (∀ i j k, k < s → ‖U i j k‖ ≤ M ∧ ‖V i j k‖ ≤ M ∧
      ∀ u v, ‖U i j k u v - V i j k u v‖ ≤ a) →
    (∀ i j, ‖assignedCol (R i) (r i) j‖ ≤ M) →
    (∀ i j u v, ‖right i j u v - assignedCol (R i) (r i) j u v‖ ≤ a) →
    0 ≤ δ → ((s : ℝ)+2)*M^(s+1)*(2 : ℝ)^(-(bits : ℝ)) ≤ δ →
    Real.sqrt (Fintype.card (Entry s d))*δ ≤ (2 : ℝ)^(-prec) →
    (∀ i, ‖weight i - w i‖ ≤ radius) → (∀ i, arrayNorm (Z i) ≤ B) →
    (∀ j, gaussianMass (p j) ≤ mass) →
    (2 : ℝ)^(-prec+D+lossExp+E) + (Fintype.card Ω : ℝ)*radius*B^t +
      Real.sqrt ((Fintype.card (ChainEntries s d t) : ℝ)*mass^2/(2^(b+1))^2) ≤ err →
    RoundedFactors T weight t p N b lossExp err := by
  intro S V Z p w hm hp ht hb hh hT ha hr hw hu he hs hy hx hd hbudget hδ hc hz hmass loss
  refine {
    κ := Fin A × (I × H), A := left, B := fun i => assignedRow (L i) (l i),
    s := fun i j => pairedSteps (U i j) (V i j) s,
    X := right, Y := fun i => assignedCol (R i) (r i), Z := Z,
    bits := bits, M := M, R := B, P := prec, D := D, H := E,
    hm := hm, hp := hp, ht := ht, hb := hb, hh := hh, hT := ?_, hZ := ?_,
    ha := ha, r := a, hr := hr, hwidth := hw, hunit := hu, he := he, hs := ?_,
    hy := hy, hx := hx, δ := δ, hd := hd, budget := ?_, hδ := hδ,
    c' := w, radius := radius, hc' := hc, hz := hz, mass := mass, heval := ?_,
    hmass := hmass, loss := loss }
  · intro i j
    rw [(pairedProducts _ _ _).1,hT]
  · intro i j
    rw [(pairedProducts _ _ _).2]
    simp only [Z,evaluatedEntry,Matrix.mul_assoc]
    simp only [Matrix.mul_apply,Matrix.map_apply,
      assignedRow,assignedCol,Matrix.of_apply,V]
  · intro i j x h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    exact hs i j k (by simpa using hk)
  · intro i j
    simpa [pairedSteps] using hbudget
  · intro j
    exact weightedEval (C := fun _ : Ω => Fin A) (H := fun _ : Ω => I × H)
      t N (fun _ : Unit => q) (fun _ => S) (fun _ => L) (fun _ => R) l m r
      (fun _ => w) (fun _ => Z) (fun _ _ => rfl) (fun _ _ => rfl) () j

end
end Q484.Tensor
