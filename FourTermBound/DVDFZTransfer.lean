module

public import FourTermBound.DVDFZRoad

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open DI.Sample Tensor
variable [NeZero q]

lemma law_one (D : ℕ) (f : Pt n → ℝ) (Y : Blocks n m q) :
    avg (cube m q) (fun t => f (rems q ((unpack Y).2 + times D (motion (unpack Y).1 t)))) =
      Mixing.along q (fun x : Group n q => f (liftZ x)) (stretch n m q D Y) := by
  rw [cube_fin]
  simp only [evaluation,Mixing.along]

lemma mean_z (D m : ℕ) (q : ℕ) [NeZero q] (f : Pt n → ℝ) :
    avg ((Fintype.piFinset fun _ : Fin n => cube m q) ×ˢ cube n q)
      (fun A => avg (cube m q) (fun t => f (rems q (A.2 + times D (motion A.1 t))))) =
      avg (cube n q) f := by
  rw [road_group,cube_group]
  simp_rw [law_one,Mixing.along]
  rw [avg.commute]
  apply Eq.trans _ (avg.const (s:=(univ:Finset (Fin m → Fin q))) univ_nonempty _)
  apply avg.congr
  intro t _
  let T := (Mixing.evaluate (Group n q) t).comp (stretch n m q D)
  have ht : Function.Surjective T := by
    intro x
    exact ⟨(x,0),by simp [T,Mixing.evaluate,stretch]⟩
  exact Mixing.uniform T ht (fun x => f (liftZ x))

theorem contraction_z {p : ℕ} (hp : Nat.Prime p) (he : q = p^r) (hc : D.Coprime q)
    (hb : 100 ≤ B) (hB : B ≤ p) (f : Pt n → ℝ) (hf : avg (cube n q) f = 0) :
    avg ((Fintype.piFinset fun _ : Fin n => cube 32 q) ×ˢ cube n q)
      (fun A => (avg (cube 32 q) (fun t => f (rems q (A.2 + times D (motion A.1 t)))))^2) ≤
      ((B^16)⁻¹)^2 * avg (cube n q) (fun x => f x^2) := by
  rw [road_group,cube_group]
  rw [cube_group] at hf
  simp_rw [law_one]
  rw [Mixing.uniform _ (stretch_onto hc n 32)
    (fun Y => Mixing.along q (fun x : Group n q => f (liftZ x)) Y ^ 2)]
  subst q
  exact Mixing.block_cost hp (q:=r) zero_block hb hB (fun x => f (liftZ x)) hf


end DF.Residues
end FourTerm
