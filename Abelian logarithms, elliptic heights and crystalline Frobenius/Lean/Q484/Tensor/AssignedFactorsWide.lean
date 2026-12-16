import Q484.Tensor.AssignedFactors
import Q484.Tensor.PadGauge

namespace Q484.Tensor
open Q484.Upper Q484.Spectral Q484.Criterion Polynomial
open scoped Matrix.Norms.Operator
noncomputable section

variable {Ω κ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype κ] [DecidableEq κ]
  {s d t : ℕ} {A ρ : Ω → ℕ} {I H : Ω → Type}
  [∀ i, Fintype (I i)] [∀ i, Fintype (H i)]
  [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (H i)]

abbrev AssignedWidth (A : Ω → ℕ) (I H : Ω → Type) := Σ i, Fin (A i) × (I i × H i)

def widthInclusion (A : Ω → ℕ) (I H : Ω → Type) (i : Ω) :
    (Fin (A i) × (I i × H i)) ↪ AssignedWidth A I H :=
  ⟨fun x => ⟨i,x⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩

private def wideSteps (U V : ℕ → Matrix κ κ ℂ) (n : ℕ) :=
  (List.range n).reverse.map (fun k => (U k,V k))

private theorem wideProducts (U V : ℕ → Matrix κ κ ℂ) (n : ℕ) :
    ((wideSteps U V n).map Prod.fst).prod = gaugeProduct U n ∧
    ((wideSteps U V n).map Prod.snd).prod = gaugeProduct V n := by
  induction n with
  | zero => simp [wideSteps,gaugeProduct]
  | succ n ih =>
    have h : wideSteps U V (n+1) = (U n,V n) :: wideSteps U V n := by
      simp [wideSteps,List.range_succ]
    simp only [h,List.map_cons,List.prod_cons,ih.1,ih.2,gaugeProduct,and_self]

set_option maxHeartbeats 2400000 in
def assignedFactorsWide
    (c : (i : Ω) → Fin s → Fin 2 → Fin (A i) → Matrix (H i) (H i) GaussianInt[X])
    (P : (i : Ω) → Fin s → Fin 2 → Matrix (Fin (A i) × (I i × H i)) (Fin (ρ i)) GaussianInt[X])
    (Q : (i : Ω) → Fin s → Fin 2 → Matrix (Fin (ρ i)) (Fin (A i) × (I i × H i)) GaussianInt[X])
    (L : (i : Ω) → Matrix (EndIndex s d) (Fin (A i) × (I i × H i)) GaussianInt[X])
    (R : (i : Ω) → Matrix (Fin (A i) × (I i × H i)) (EndIndex s d) GaussianInt[X])
    (q : Ω → GaussianInt[X]) (l m r : Ω → ℕ) (N b bits : ℕ)
    (T : Ω → Entry s d → ℂ) (weight : Ω → ℂ)
    (left : (i : Ω) → Entry s d → Matrix Unit (Fin (A i) × (I i × H i)) ℂ)
    (right : (i : Ω) → Entry s d → Matrix (Fin (A i) × (I i × H i)) Unit ℂ)
    (U : (i : Ω) → Entry s d → ℕ → Matrix (Fin (A i) × (I i × H i)) (Fin (A i) × (I i × H i)) ℂ)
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
    (Fintype.card (AssignedWidth A I H) : ℝ)*a ≤ (2 : ℝ)^(-(bits : ℝ)) →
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
  let e := widthInclusion A I H
  refine {
    κ := AssignedWidth A I H, A := fun i j => padLeft (e i) (left i j),
    B := fun i j => padLeft (e i) (assignedRow (L i) (l i) j),
    s := fun i j => wideSteps (fun k => padMatrix (e i) (U i j k)) (fun k => padMatrix (e i) (V i j k)) s,
    X := fun i j => padRight (e i) (right i j),
    Y := fun i j => padRight (e i) (assignedCol (R i) (r i) j), Z := Z,
    bits := bits, M := M, R := B, P := prec, D := D, H := E,
    hm := hm, hp := hp, ht := ht, hb := hb, hh := hh, hT := ?_, hZ := ?_,
    ha := fun i j => (padLeft_norm_le _ _).trans (ha i j), r := a, hr := hr, hwidth := hw, hunit := hu, he := fun i j => padLeft_sub_le _ _ _ hr (he i j), hs := ?_,
    hy := fun i j => (padRight_norm_le _ _).trans (hy i j), hx := fun i j => padRight_sub_le _ _ _ hr (hx i j), δ := δ, hd := hd, budget := ?_, hδ := hδ,
    c' := w, radius := radius, hc' := hc, hz := hz, mass := mass, heval := ?_,
    hmass := hmass, loss := loss }
  · intro i j
    rw [(wideProducts _ _ _).1,padGauge,hT]
  · intro i j
    rw [(wideProducts _ _ _).2,padGauge]
    simp only [Z,evaluatedEntry,Matrix.mul_assoc]
    simp only [Matrix.mul_apply,Matrix.map_apply,
      assignedRow,assignedCol,Matrix.of_apply,V]
  · intro i j x h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    obtain ⟨h₁,h₂,h₃⟩ := hs i j k (by simpa using hk)
    exact ⟨(padMatrix_norm_le _ _).trans h₁, (padMatrix_norm_le _ _).trans h₂,
      padMatrix_sub_le _ _ _ hr h₃⟩
  · intro i j
    simpa [wideSteps] using hbudget
  · intro j
    exact weightedEval (C := fun i : Ω => Fin (A i)) (H := fun i : Ω => I i × H i)
      t N (fun _ : Unit => q) (fun _ => S) (fun _ => L) (fun _ => R) l m r
      (fun _ => w) (fun _ => Z) (fun _ _ => rfl) (fun _ _ => rfl) () j

end
end Q484.Tensor
