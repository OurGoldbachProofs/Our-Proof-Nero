import Q484.MixedFull.PhysicalWave

namespace Q484.Mixed
open Q484.Local Q484.Smooth

variable {A G F Vars : Type} {d J : ℕ} [DecidableEq A] [Field F]
local notation "Y" => JetIndex d J × A
local notation "X₀" => JetIndex d J × G

noncomputable def nodeRaw (hJ : 0 < J) (e : G ≃ A)
    (raw : Matrix Y Y (MvPolynomial Vars F)) : Matrix X₀ X₀ (MvPolynomial Vars F) :=
  let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) e
  (physicalize hJ raw).submatrix p p

def nodePerm (d J : ℕ) (e : G ≃ A) (s : Equiv.Perm A) : Equiv.Perm (JetIndex d J × G) :=
  Equiv.prodCongr (Equiv.refl (JetIndex d J)) ((e.trans s).trans e.symm)

noncomputable def nodeEval (s : Equiv.Perm A) (x : Vars → F)
    (raw : Matrix Y Y (MvPolynomial Vars F)) : Matrix Y Y F :=
  (waveShear (Equiv.prodCongr (Equiv.refl (JetIndex d J)) s) raw).map (MvPolynomial.eval x)

theorem nodeRaw_eval (hJ : 0 < J) (e : G ≃ A) (s : Equiv.Perm A) (x : Vars → F)
    (raw : Matrix Y Y (MvPolynomial Vars F)) :
    let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) e
    (waveShear (nodePerm d J e s) (nodeRaw hJ e raw)).map (MvPolynomial.eval x) =
      (physicalize hJ (nodeEval s x raw)).submatrix p p := by
  intro p
  unfold nodeEval
  rw [← physical_wave]
  apply Matrix.ext
  rintro ⟨i,u⟩ ⟨j,v⟩
  simp [nodeRaw, nodePerm, p, waveShear]

noncomputable def pullNode (e : G ≃ A)
    (raw : Matrix Y Y (MvPolynomial Vars F)) : Matrix X₀ X₀ (MvPolynomial Vars F) :=
  let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) e
  raw.submatrix p p

theorem pullNode_eval (e : G ≃ A) (s : Equiv.Perm A) (x : Vars → F)
    (raw : Matrix Y Y (MvPolynomial Vars F)) :
    let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) (e.trans s)
    (waveShear (nodePerm d J e s) (pullNode e raw)).map (MvPolynomial.eval x) =
      (raw.map (MvPolynomial.eval x)).submatrix p p := by
  intro p
  apply Matrix.ext
  rintro ⟨i,u⟩ ⟨j,v⟩
  simp [pullNode, nodePerm, p, waveShear]

end Q484.Mixed
