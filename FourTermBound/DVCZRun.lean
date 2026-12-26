module

public import FourTermBound.DVCZChoice

@[expose] public section

noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels.Strong
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

-- Specialization of AISources, AIBan, AIOne, AIRun to the optimizer preserving all square bounds.

section
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t R J T K v B C c r j : ℝ}
variable {W : ℝ → Finset G} {U Q X S M V : Finset G}

theorem get_rows (o : Opt A U W b L D g z s t h P)
    (p : Level L D g z s R J T K v B r j) (ev : Eligible h P b z r V)
    (bh : Bound (smooth h V) b j) (hy : Y.Nonempty) (sub : Y ⊆ P) (pay : Paid (size P) (size Y) (T/10^9)) :
    ∃ X ⊆ Y, ∃ M ⊆ Y, X.Nonempty ∧ M.Nonempty ∧
      Paid (size Y) (size X) (fee j v) ∧ Paid (size Y) (size M) (fee j v) ∧
      ∀ y ∈ X, 99/100 ≤ goodAt (level (kernel (smooth h V) b) (exp (z-v))) M y := by
  obtain ⟨n,tiny,cost⟩ := p.self_n
  have large := mean_lower hy hy bh.kn (exp_pos _).le
    (stable o p ev hy sub pay) n
  have lo : 1 ≤ exp (z-v/2) := one_le_exp_iff.mpr (by linarith only [p.vz,p.vp])
  obtain ⟨V,vy,M,my,l,r,f⟩ := sift_fine hy hy id bh lo
    (exp_pos _).le (by norm_num) tiny large
  rw [image_id,←exp_add,show -(v/2)+(z-v/2)=z-v by ring] at f
  exact ⟨V,vy,M,my,f.ft,f.fm,cost16 (size_nonneg _) l cost,cost16 (size_nonneg _) r cost,
    good_at f⟩
end


section
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t R J T K v B C c r j : ℝ}
variable {W : ℝ → Finset G} {U Q X S M V : Finset G}

theorem cannot_spread (o : Opt A U W b L D g z s t h P)
    (p : Level L D g z s R J T K v B r j) (ev : Eligible h P b z r V)
    (bh : Bound (smooth h V) b j)
    (room : ∀ y ∈ P, ∀ x ∈ Q, ∀ a ∈ Q, y+(x-a) ∈ U ∧ y+(x-a) ∈ W (t+1))
    {N : G → Finset G} {a : G} (hx : X.Nonempty) (sub : X ⊆ Q)
    (ha : a ∈ X) (nh : ∀ x ∈ X, (N x).Nonempty)
    (ns : ∀ x ∈ X, N x ⊆ P) (ms : M ⊆ P)
    (price : Paid (size P) (size M) (T/10^9)) :
    Moving.spreadAvg (level (kernel (smooth h V) b) (exp (z-v))) X N
      (Moving.heavy X N a (exp K*size P)) M a < exp (-(2*B)) := by
  by_contra! high
  have pp := size_pos.mpr o.best.ne
  have pm := size_pos.mp (price.pos pp)
  obtain ⟨n,tiny,pow,cost⟩ := p.growth_n
  have hu := one_le_exp_iff.mpr (show 0 ≤ z-2*v by linarith only [p.vz,p.vp])
  obtain ⟨Y,ys,Z,zs,ly,lz,f⟩ := grow hx nh pm bh
    (mul_pos (exp_pos K) pp) (exp_pos (-(2*B))) (exp_pos _).le hu (exp_pos _).le
    (by linarith only [p.ro] : 1 ≤ 10^20*R) tiny pow high
  rw [←exp_add,show -v+(z-2*v)=z-3*v by ring] at f
  have u : exp (z-4*v) ≤ energy (kernel (smooth h V) b) Y Z :=
    p.fine_mean.trans (energy_fine bh f (exp_pos _).le)
  have pay : Paid (size P) (size Z) (K/10^6) := by
    have b0 := cost16 (size_nonneg M) lz (le_refl _)
    exact (price.trans b0).relax (size_nonneg _)
      (by linarith only [p.lower,p.kp,cost,p.bp])
  have bound := o.price o.best.ne (zs.trans ms) pay
    (by linarith only [p.kp]) (by linarith only [p.upper,mul_pos p.toPlan.dp p.toPoint.zp,p.toPlan.dp])
  have cap : 2*s*(K/10^6)/D ≤ v := by
    apply (div_le_iff₀ p.toPlan.dp).mpr
    linarith only [p.ve,mul_pos p.sp p.kp]
  rw [sub_eq_add_neg,exp_add] at u
  have selfY := use_cross (smooth h V) bh.bp.le u
    ((smoothing_le h bh.bp.le ev.1 Z).trans
      (bound.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr cap) (exp_pos z).le)))
  have large : Paid (size P) (size Y) (-(K/2)) := by
    have a1 : Paid (size P) (exp K*size P*exp (-(2*B))) (-K+2*B) := by
      rw [Paid.neg_bound,neg_add,neg_neg,exp_add]
      exact le_of_eq (by ring)
    exact (a1.trans (cost16 (by positivity) ly (le_refl _))).relax (size_nonneg _)
      (by linarith only [cost,p.kp])
  have r : ∀ y ∈ Y, y ∈ U ∧ y ∈ W (t+1) := by
    intro y hy
    obtain ⟨⟨x,w,i⟩,hi,rfl⟩ := mem_image.mp (ys hy)
    obtain ⟨i1,i2⟩ := mem_sigma.mp hi
    exact room w (ns x i1 (mem_product.mp i2).1) x (sub i1) a (sub ha)
  exact o.no_growth (by linarith only [p.huge]) p.upper p.ve
    (fun y hy => (r y hy).1) (fun y hy => (r y hy).2) large (by rw [sub_eq_add_neg,exp_add]; exact selfY.trans (smoothing_le h bh.bp.le ev.1 Y))
end


section
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t R J T K v B C c r j : ℝ}
variable {W : ℝ → Finset G} {U Q X S M V : Finset G}

theorem one (o : Opt A U W b L D g z s t h P)
    (p : Level L D g z s R J T K v B r j) (ev : Eligible h P b z r V)
    (bh : Bound (smooth h V) b j)
    (room : ∀ y ∈ P, ∀ x ∈ Q, ∀ a ∈ Q, y+(x-a) ∈ U ∧ y+(x-a) ∈ W (t+1))
    {N : G → Finset G} (xq : X ⊆ Q)
    (u : Pack P Y X N C c)
    (ck : K ≤ C) (cl : c + fee j v + 10*B ≤ T/10^9) :
    ∃ Z ⊆ X, Paid (size X) (size Z) (charge C B) ∧
      ∃ Y' N', Pack P Y' Z N' K (c + fee j v + 10*B) := by
  have pn := o.best.ne
  have pp := size_pos.mpr pn
  have small : c ≤ T/10^9 := by linarith only [cl,p.bp,p.fee_pos]
  have r := fun x hx => get_rows o p ev bh (size_pos.mp ((u.count x hx).pos pp)) (u.inside x hx)
    ((u.count x hx).relax (size_nonneg _) small)
  choose! J subJ M m nj nm price1 price2 tests using r
  have pack : Pack P Y X J C (c+fee j v) :=
    ⟨u.ne,fun x hx => (subJ x hx).trans (u.inside x hx),
      fun x hx y hy => u.cover x hx y (subJ x hx hy),
      fun x hx => (u.count x hx).trans (price1 x hx), u.bound⟩
  have e : c+fee j v ≤ T/10^9 := by linarith only [cl,p.bp]
  have a : c+fee j v ≤ C := by linarith only [e,p.lower,ck,p.kp]
  obtain ⟨R,rx,a,ha,cost,hit⟩ := narrow_shifts (M:=M) p pn pack ck a
    (fun x hx y hy => u.cover x hx y (m x hx hy))
    (fun x hx => (u.count x hx).trans (price2 x hx)) tests
  have rn : R.Nonempty := ⟨a,ha⟩
  have jn := fun x hx => nj x (rx hx)
  have ma : M a ⊆ P := (m a (rx ha)).trans (u.inside a (rx ha))
  let V := Moving.heavy R J a (exp K * size P)
  have lo := cannot_spread o p ev bh room rn (rx.trans xq) ha jn
    (fun x hx => pack.inside x (rx hx)) ma
    (((u.count a (rx ha)).trans (price2 a (rx ha))).relax (size_nonneg _) e)
  obtain ⟨Z,zr,zn,pay,small⟩ := catch_rows rn jn (nm a (rx ha))
    (by linarith only [p.bign] : 10 ≤ B) hit lo
  let F := fun x => (J x).filter (fun y => y+(x-a) ∈ V)
  refine ⟨Z,zr.trans rx,(cost.trans pay).relax (size_nonneg _) (by linarith),
    translate V a,F,zn,?_,?_,?_,?_⟩
  · intro x hx
    exact (filter_subset _ _).trans (pack.inside x (rx (zr hx)))
  · intro x hx y hy
    rw [translate_mem]
    have r : y+(x-a) ∈ V := (mem_filter.mp hy).2
    convert r using 2
    abel
  · intro x hx
    exact ((pack.count x (rx (zr hx))).trans (small x hx)).relax
      (size_nonneg _) (by linarith only [p.bp])
  · rw [size_translate]
    exact Moving.heavy_bound rn jn a (mul_nonneg (exp_pos _).le pp.le)
end


section
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t R J T K v B C c r j : ℝ}
variable {W : ℝ → Finset G} {U Q X S M V : Finset G}

theorem start (o : Opt A U W b L D g z s t h P)
    (p : Plane L D g z s R J T) (room : Room P U Q W t)
    (zero : (0:G) ∈ Q) (cost : Paid (size U) (size P) (3*D))
    (a : Choice h P b z 1 j) (jl : j ≤ L) (rate : j*R ≤ J*1) :
    State P Q D s R J T 1 := by
  have init : Pack P U Q (fun _ => P) (3*D) 0 := by
    refine ⟨⟨_,zero⟩,fun _ _ => Subset.rfl,?_,fun _ _ => Paid.refl _,cost⟩
    intro x hx y hy
    simpa using (room y hy x hx 0 zero).1
  obtain ⟨V,e,bh⟩ := a.witness
  have lv := p.wide a.jl jl rate
  obtain ⟨X,xq,u,Y,N,pk⟩ := one o lv e bh room Subset.rfl init p.broad_le
    (by linarith only [lv.reserve,p.tp])
  exact ⟨X,xq,u.relax (size_nonneg _) p.first,Y,N,_,_,pk,p.first_width,p.first_C,
    by unfold allowed; linarith only [lv.reserve,p.tp]⟩

theorem advance (o : Opt A U W b L D g z s t h P)
    (p : Plane L D g z s R J T) (room : Room P U Q W t)
    (pr : 1 ≤ r) (le : r ≤ R)
    (a : Choice h P b z r j) (jl : j ≤ L) (rate : j*R ≤ J*r)
    (st : State P Q D s R J T r) :
    ∃ X ⊆ Q, Paid (size Q) (size X) (spent D J R (r*10^16)) ∧
      ∃ Y N c, Pack P Y X N (width D s r) c ∧ c ≤ allowed T (r*10^16) ∧ c ≤ T/10^9 := by
  obtain ⟨X,xq,pay,Y,N,C,c,pk,ck,cap,hc⟩ := st
  obtain ⟨V,e,bh⟩ := a.witness
  have lv := p.thin pr le a.jl jl rate
  have ok := lv.enough hc
  obtain ⟨Z,zx,pz,Y',N',pk'⟩ := one o lv e bh room xq pk ck ok.2
  exact ⟨Z,zx.trans xq,(pay.trans pz).relax (size_nonneg _) (p.next pr cap),Y',N',_,pk',ok⟩

theorem run_levels (o : Opt A U W b L D g z s t h P)
    (p : Plane L D g z s R J T) (room : Room P U Q W t)
    {n : ℕ} (nr : R = idx (n+1)) (f : ℕ → ℝ)
    (a : ∀ i, Choice h P b z (idx i) (f i)) (jl : ∀ i, f i ≤ L)
    (rate : ∀ i ≤ n+1, f i*R ≤ J*idx i)
    (zero : (0:G) ∈ Q) (cost : Paid (size U) (size P) (3*D)) :
    ∃ X ⊆ Q, Paid (size Q) (size X) (10^121*D*J) ∧
      ∃ Y N, Pack P Y X N T (T/10^9) := by
  have loop (i : ℕ) (hi : i ≤ n+1) : State P Q D s R J T (idx i) := by
    induction i with
    | zero =>
      have b0 := a 0
      have g0 := rate 0 (by omega)
      rw [idx_zero] at b0 g0 ⊢
      exact start o p room zero cost b0 (jl 0) g0
    | succ i ih =>
      have k : i ≤ n+1 := by omega
      have up : idx i ≤ R := nr ▸ idx_mono k
      obtain ⟨Z,zq,pay,Y,N,c,v,w,_⟩ :=
        advance o p room (idx_one i) up (a i) (jl i) (rate i k) (ih k)
      rw [idx_step]
      exact ⟨Z,zq,pay,Y,N,_,c,v,(p.next_C (idx_one i)).1,(p.next_C (idx_one i)).2,w⟩
  have b0 := a (n+1)
  have g0 := rate (n+1) le_rfl
  have st := loop (n+1) le_rfl
  rw [←nr] at b0 g0 st
  obtain ⟨X,xq,pay,Y,N,c,pk,_,small⟩ :=
    advance o p room p.ro le_rfl b0 (jl _) g0 st
  rw [p.finish] at pk
  exact ⟨X,xq,pay.relax (size_nonneg _) (p.last le_rfl),Y,N,pk.ne,pk.inside,pk.cover,
    fun x hx => (pk.count x hx).relax (size_nonneg _) small,pk.bound⟩
end

end ShiftRoth.Pair.Optimize.Levels.Strong
