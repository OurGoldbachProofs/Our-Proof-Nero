import Q484.MovingCompare.ChainField

namespace Q484.MovingCompare
open Q484.Upper Q484.Smooth Q484.Compression Q484.Quant

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K]

structure LocalInput (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K) {s d : ℕ}
    (base : Entry s d → K) (model : Entry s d → ℂ) (precision : ℝ) where
  J : Type
  L : Type
  S : Type
  [finJ : Fintype J]
  [decJ : DecidableEq J]
  X : J → Type
  Y : J → Type
  [finX : ∀ j, Fintype (X j)]
  [decX : ∀ j, DecidableEq (X j)]
  [finY : ∀ j, Fintype (Y j)]
  [decY : ∀ j, DecidableEq (Y j)]
  U : L → ∀ j, Matrix (X j) (X j) K
  E : Type
  [normE : NormedAddCommGroup E]
  loc : L → ∀ j, Matrix (X j) (X j) ℂ
  ideal : E → L → ∀ j, Matrix (X j) (X j) ℂ
  x : E
  y : E
  radius : ℝ
  hy : ‖y - x‖ ≤ radius
  A : J → ℝ
  Lip : J → ℝ
  shift : J → ℝ
  terms : S → List (K × List L)
  word : (Fin s → Fin 2) → List S
  out : Matrix (ChainEnd s d) (∀ j, X j) K
  input : Matrix (∀ j, X j) (ChainEnd s d) K
  corr : S → Matrix (∀ j, X j) (∀ j, X j) K
  b : J → ℝ
  δ : J → ℝ
  R : ℝ
  P : ℝ
  C : ℝ
  loss : ℝ
  hB : 1 ≤ ∏ j, b j
  hd : 0 ≤ ∑ j, δ j
  hp : 0 ≤ P
  hc : 0 ≤ C
  hU : ∀ l j r s, ‖orbitEmbedding τ g (U l j r s)‖ ≤ A j
  hL : ∀ l j r s, ‖loc l j r s‖ ≤ shift j
  hcLip : ∀ j, 0 ≤ Lip j
  hI : ∀ z, ‖z - x‖ ≤ radius → ∀ l j r s,
    ‖ideal z l j r s - ideal x l j r s‖ ≤ Lip j * ‖z - x‖
  hδ : ∀ j, Lip j * radius + shift j ≤ δ j * b j
  hb : ∀ j, A j + δ j * b j ≤ b j
  T : ℝ
  hT : ∀ a x y, ‖orbitEmbedding τ g (corr a x y)‖ ≤ T
  hR : P * (∏ j, b j) + T ≤ R
  ho : ∀ x y, ‖orbitEmbedding τ g (out x y)‖ ≤ R
  hi : ∀ x y, ‖orbitEmbedding τ g (input x y)‖ ≤ R
  hs : ∀ a, stationCost (Fintype.card (∀ j, X j)) (∏ j, b j)
    ((terms a).map fun c => (orbitEmbedding τ g c.1, c.2)) ≤ P
  hw : ∀ w, (Fintype.card (∀ j, X j) : ℝ) * R *
    ((Fintype.card (∀ j, X j) : ℝ) ^ (word w).length * ((word w).length + 1 : ℕ) *
      R ^ (word w).length) * P ≤ C
  hcost : (Fintype.card (Entry s d) : ℝ) * C ≤ (2 : ℝ) ^ loss
  hprec : ((∑ j, δ j) * ∏ j, b j) * (2 : ℝ)^loss ≤ (2 : ℝ)^(-precision)
  f : L → ∀ j, Y j → ℂ
  r : L → J → ℕ
  I : J → ℝ
  Q : J → ℝ
  D : ℝ
  actual : base = fieldArray (fun l => fieldProduct (U l)) terms corr word out input
  realization :
    let V : L → ∀ j, Matrix (X j) (X j) ℂ := fun l j u v =>
      changeLetter (orbitEmbedding τ g (U l j u v)) (ideal x l j u v)
        (ideal y l j u v) (loc l j u v)
    let σ := (orbitEmbedding τ g).toRingHom
    let coeff := fun a => (terms a).map fun c => (σ c.1, c.2)
    let main := fun a => station
      (fun l => Matrix.diagonal (fun y : ∀ j, Y j => ∏ j, f l j (y j))) (coeff a)
    (∀ j, ∃ i : Matrix (Y j) (X j) ℂ, ∃ p : Matrix (X j) (Y j) ℂ,
      p * i = 1 ∧ (∀ x y, ‖i x y‖ ≤ I j) ∧ (∀ x y, ‖p x y‖ ≤ Q j) ∧
      ∀ l, (i * V l j * p - Matrix.diagonal (f l j)).rank ≤ r l j) ∧
    (∀ a x y, ‖main a x y‖ ≤ D) ∧
    model = orbitSlice (fun a => station (fun l => piMatrix (V l)) (coeff a) + (corr a).map σ)
      word (out.map σ) (input.map σ)

theorem LocalInput.data {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {s d : ℕ}
    {base : Entry s d → K} {model : Entry s d → ℂ} {precision : ℝ}
    (cert : LocalInput τ g base model precision) :
    Nonempty (ChainData τ g base model precision) := by
  obtain @⟨J,L,S,finJ,decJ,X,Y,finX,decX,finY,decY,U,E,normE,loc,ideal,x,y,radius,hy,
    A,Lip,shift,terms,word,out,input,corr,b,δ,R,P,C,loss,hB,hd,hp,hc,hU,hL,hcLip,hI,hδ,hb,
    T,hT,hR,ho,hi,hs,hw,hcost,hprec,f,r,I,Q,D,actual,realization⟩ := cert
  obtain ⟨sel,hm,eq⟩ := realization
  rw [actual, eq]
  exact (changedFieldChain τ g U loc ideal x y hy A Lip shift terms word out input corr
    b δ R P C loss precision hB hd hp hc hU hL hcLip hI hδ hb T hT hR ho hi hs hw hcost
    hprec f r I Q D sel hm).1

end Q484.MovingCompare
