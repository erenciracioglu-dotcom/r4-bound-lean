module

public import FourTermBound.DVFreeKernel

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

variable {r : ℕ}

def signal (D : System j s n a d k) (b : Pt a) (y x : Pt D.m) :=
  pairing (fun i => polar (top (D.P i)) y x) b

lemma signal_comm (D : System j s n a d k) (b : Pt a) (x y : Pt D.m) :
    signal D b x y = signal D b y x := by
  unfold signal pairing
  exact sum_congr rfl fun i _ => congrArg (· * b i) (polar_comm (top (D.P i)) x y)

lemma signal_combine (D : System j s n a d k) (b : Pt a) (V : Fin m → Pt D.m)
    (c : Pt m) (x : Pt D.m) :
    signal D b (combine V c) x = ∑ i, c i * signal D b (V i) x := by
  simp only [signal,pairing,polar_combine,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

lemma polar_axes (F : Form m) (i j : Fin m) : polar F (axis i) (axis j) = symm F i j := by
  rw [polar,pairing_axis]
  simp [linear,axis,Pi.single_apply,mul_ite]

lemma measure_minor (D : System j s n a d k) (b : Pt a)
    (row col : Fin r → Fin D.m) (c : Pt r) (i : Fin r) :
    signal D b (axis (row i)) (combine (fun j => axis (col j)) c) =
      (D.minor b row col).mulVec c i := by
  rw [signal_comm,signal_combine]
  refine sum_congr rfl fun j _ => ?_
  rw [signal_comm,mul_comm]
  simp only [signal,pairing,polar_axes,System.minor,Matrix.of_apply,symm,top,Quadric.hessian]
  exact congrArg (· * c j) (sum_congr rfl fun _ _ => mul_comm _ _)

def measures (D : System j s n a d k) (b : Pt a) (V : Fin m → Pt D.m) :
    Fin m → Pt D.m := fun i j => signal D b (V i) (axis j)

lemma measure_eq (D : System j s n a d k) (b : Pt a) (V : Fin m → Pt D.m)
    (x : Pt D.m) (i : Fin m) :
    linear (measures D b V) x i = signal D b (V i) x := by
  have he : combine axis x = x := by
    ext j
    simp [combine,axis,Pi.single_apply,mul_ite]
  rw [signal_comm,← he,signal_combine,he]
  exact sum_congr rfl fun _ _ => by rw [measures,signal_comm,mul_comm]

theorem independent_signals (hp : p.Prime) {b : Pt a}
    {row col : Fin r → Fin D.m} (hn : ¬ (p:ℤ) ∣ (D.minor b row col).det)
    {B : Fin m → Pt r} (hb : Independent p B) :
    Onto (measures D b (fun i => combine (fun j => axis (row j)) (B i))) p := by
  intro y
  obtain ⟨u,hu⟩ := hb.onto hp.pos y
  obtain ⟨c,hc⟩ := minor_onto _ hp hn u
  refine ⟨combine (fun j => axis (col j)) c,Matches.trans ?_ hu⟩
  intro i
  rw [measure_eq,signal_combine,linear]
  simp_rw [measure_minor]
  exact (hc.linear B) i

end CY
end FourTerm
