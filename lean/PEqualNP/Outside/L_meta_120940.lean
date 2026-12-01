import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120940.Minor

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 272

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 136 := ((x >>> 136) ^^^ x).setWidth 136
def cuts (ws : List W) : BitVec 136 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 136) ++ (0 : BitVec 136)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 136) (w : W) : Prop :=
  w.getLsbD (136+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 136) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 136+i.val < 272 := by omega
  have hi' : i.val < 272 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 136) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 136)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

noncomputable section Fast

def M120 : ℕ := (2 ^ 272 - 1)
def M60 : ℕ := (2 ^ 136 - 1)
def P60 : ℕ := (0x1 <<< 136)
def gN : ℕ := ((2 ^ 136 - 1) <<< 136)

def nsep (x : ℕ) : ℕ := Nat.mod (Nat.xor (Nat.shiftRight x 136) x) P60

def ncuts (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep w) ih) ws

def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

def nisGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w t _ => List.rec (motive := fun _ => Bool)
      (Bool.rec (Nat.beq w M60) true (Nat.beq w gN)) (fun _ _ _ => false) t) ws

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w

def revK (xs : List ℕ) (acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc))
    xs acc

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)

def orB (x y : Bool) : Bool := Bool.rec y true x

def one0 (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  Bool.rec false
    (frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
      insK w2 r (fun c => call next c)))))
    (Nat.beq (Nat.lor (nsep w) base) M60)

def pair0 (next : List ℕ → Bool) (a b _sa _sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (one0 next base pre mid post (Nat.land a b))
  (orB (one0 next base pre mid post (Nat.lor a b))
  (orB (one0 next base pre mid post (Nat.land a (Nat.sub M120 b)))
    (one0 next base pre mid post (Nat.land b (Nat.sub M120 a)))))

def reb (pre mid post : List ℕ) (k : List ℕ → Bool) : Bool :=
  revK mid post (fun m => revK pre m k)

def oneG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    Bool :=
  frc w (fun w2 =>
    orB (Bool.rec false (reb pre mid post (fun r => insK w2 r (fun c => call next c)))
      (Nat.beq (Nat.lor (nsep w2) base) M60))
    (orB (Bool.rec false
        (reb pre mid post (fun r => insK a r (fun r1 => insK w2 r1 (fun c => call next c))))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sa) M60))
    (orB (Bool.rec false
        (reb pre mid post (fun r => insK b r (fun r1 => insK w2 r1 (fun c => call next c))))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sb) M60))
      (Bool.rec false
        (reb pre mid post (fun r =>
          insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c)))))
        (Nat.ble 2 extra)))))

def pairG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (oneG next extra a b sa sb base pre mid post (Nat.land a b))
  (orB (oneG next extra a b sa sb base pre mid post (Nat.lor a b))
  (orB (oneG next extra a b sa sb base pre mid post (Nat.land a (Nat.sub M120 b)))
    (oneG next extra a b sa sb base pre mid post (Nat.land b (Nat.sub M120 a)))))

def innerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a sa : ℕ)
    (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep b))) true
        (P a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) pre mid post))
    rest mid midCut

def outerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (ws pre : List ℕ)
    (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep a))) true
        (innerAux P a (nsep a) pre preCut rest [] 0))
    ws pre preCut

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (outerAux (pairG next (Nat.sub (Nat.succ (Nat.succ k1)) (len ws))) ws [] 0)
      (outerAux (pair0 next) ws [] 0) (Nat.beq (len ws) (Nat.succ (Nat.succ k1))))
    true (nisGoal ws)

def nopt (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (fun ws => nisGoal ws)
    (fun k1 ih ws => stepF k1 ih ws) k ws

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

def cutR (l : List ℕ) : ℕ := l.foldr (fun x c => Nat.lor c (nsep x)) 0

def baseOf (pre mid post : List ℕ) : ℕ := Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post)

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def opsN (a b : ℕ) : List ℕ :=
  [Nat.land a b, Nat.lor a b, Nat.land a (Nat.sub M120 b), Nat.land b (Nat.sub M120 a)]

abbrev Split := List ℕ × ℕ × List ℕ × ℕ × List ℕ

def innerS (pre : List ℕ) (a : ℕ) : List ℕ → List ℕ → List Split
  | [], _ => []
  | b :: post, mid => (pre, a, mid, b, post) :: innerS pre a post (b :: mid)

def outerS : List ℕ → List ℕ → List Split
  | [], _ => []
  | a :: rest, pre => innerS pre a rest [] ++ outerS rest (a :: pre)

def kids0 (base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []

def kidsG (extra a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  (if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true then [ins w (ins a r)] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true then [ins w (ins b r)] else []) ++
   (if Nat.ble 2 extra = true then [ins w (ins a (ins b r))] else [])))

def kidsPair0 (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap (kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsPairG (extra : ℕ) (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap
    (kidsG extra t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
      (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  if Nat.beq (len ws) (Nat.succ (Nat.succ k1)) = true then (outerS ws []).flatMap kidsPair0
  else (outerS ws []).flatMap (kidsPairG (Nat.sub (Nat.succ (Nat.succ k1)) (len ws)))

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by
  cases w <;> rfl

theorem revK_eq (xs : List ℕ) : ∀ (acc : List ℕ) (k : List ℕ → Bool),
    revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : revK (x :: xs) acc k = revK xs (x :: acc) k := rfl
    rw [e, ih]
    simp

theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k : List ℕ → Bool, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : insK w (x :: xs) k =
        Bool.rec (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) := rfl
    rw [e, brec, ih]
    by_cases h : Nat.ble w x = true <;> simp [ins, h]

theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call
  cases next c <;> rfl

theorem orB_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

theorem one0_eq (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    one0 next base pre mid post w = (kids0 base (rOf pre mid post) w).any next := by
  unfold one0 kids0 rOf
  rw [brec]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c
  cases c <;> simp [frc_eq, revK_eq, insK_eq, call_eq]

theorem oneG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ)
    (w : ℕ) :
    oneG next extra a b sa sb base pre mid post w =
      (kidsG extra a b sa sb base (rOf pre mid post) w).any next := by
  unfold oneG kidsG rOf reb
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec, List.any_append]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c1
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = c2
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = c3
  generalize Nat.ble 2 extra = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> simp

theorem pair0_eq (next : List ℕ → Bool) (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pair0 next a b sa sb base pre mid post =
      ((opsN a b).flatMap (kids0 base (rOf pre mid post))).any next := by
  unfold pair0 opsN
  simp only [orB_eq, one0_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

theorem pairG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pairG next extra a b sa sb base pre mid post =
      ((opsN a b).flatMap (kidsG extra a b sa sb base (rOf pre mid post))).any next := by
  unfold pairG opsN
  simp only [orB_eq, oneG_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

def HP (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (t : Split) : Bool :=
  P t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
    t.1 t.2.2.1 t.2.2.2.2

theorem innerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a : ℕ)
    (pre : List ℕ) : ∀ rest mid : List ℕ,
    innerAux P a (nsep a) pre (cutR pre) rest mid (cutR mid) =
      (innerS pre a rest mid).any (HP P) := by
  intro rest
  induction rest with
  | nil => intro mid; rfl
  | cons b post ih =>
    intro mid
    have e : innerAux P a (nsep a) pre (cutR pre) (b :: post) mid (cutR mid) =
        Bool.rec (innerAux P a (nsep a) pre (cutR pre) post (b :: mid)
            (Nat.lor (cutR mid) (nsep b)))
          true (P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
            pre mid post) := rfl
    have c : Nat.lor (cutR mid) (nsep b) = cutR (b :: mid) := rfl
    rw [e, brec, c, ih]
    simp only [innerS, List.any_cons, HP, baseOf]
    cases P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
      pre mid post <;> simp

theorem outerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) :
    ∀ ws pre : List ℕ, outerAux P ws pre (cutR pre) = (outerS ws pre).any (HP P) := by
  intro ws
  induction ws with
  | nil => intro pre; rfl
  | cons a rest ih =>
    intro pre
    have e : outerAux P (a :: rest) pre (cutR pre) =
        Bool.rec (outerAux P rest (a :: pre) (Nat.lor (cutR pre) (nsep a))) true
          (innerAux P a (nsep a) pre (cutR pre) rest [] 0) := rfl
    have c : Nat.lor (cutR pre) (nsep a) = cutR (a :: pre) := rfl
    have z : (0 : ℕ) = cutR [] := rfl
    rw [e, brec, c, ih, z, innerAux_eq]
    simp only [outerS, List.any_append]
    cases (innerS pre a rest []).any (HP P) <;> simp

theorem HP_pair0 (next : List ℕ → Bool) :
    HP (pair0 next) = fun t => (kidsPair0 t).any next := by
  funext t
  simp only [HP, pair0_eq, kidsPair0]

theorem HP_pairG (next : List ℕ → Bool) (extra : ℕ) :
    HP (pairG next extra) = fun t => (kidsPairG extra t).any next := by
  funext t
  simp only [HP, pairG_eq, kidsPairG]

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = (nisGoal ws || (kidsL k1 ws).any next) := by
  have z : (0 : ℕ) = cutR [] := rfl
  unfold stepF kidsL
  rw [brec, brec, z, outerAux_eq, outerAux_eq, HP_pair0, HP_pairG]
  cases nisGoal ws
  · cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;> simp [List.any_flatMap]
  · simp

theorem nopt_zero (ws : List ℕ) : nopt 0 ws = nisGoal ws := rfl

theorem nopt_succ (k : ℕ) (ws : List ℕ) :
    nopt (k + 1) ws = (nisGoal ws || (kidsL k ws).any (nopt k)) := by
  rw [← stepF_eq]
  rfl

end Fast

noncomputable section Bridge

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem negOne60 : (-1 : BitVec 136).toNat = M60 := by decide

theorem nsep_toNat (w : W) : nsep w.toNat = (sep w).toNat := by
  simp only [nsep, sep, BitVec.toNat_setWidth, BitVec.toNat_xor, BitVec.toNat_ushiftRight]
  rfl

theorem ncuts_cons (w : ℕ) (ws : List ℕ) : ncuts (w :: ws) = Nat.lor (nsep w) (ncuts ws) := rfl

theorem cuts_cons (a : W) (l : List W) : cuts (a :: l) = sep a ||| cuts l := rfl

theorem ncuts_map (l : List W) : ncuts (l.map BitVec.toNat) = (cuts l).toNat := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ncuts_cons, cuts_cons, BitVec.toNat_or, ih, nsep_toNat]
    rfl

theorem ncuts_append (l1 l2 : List ℕ) : ncuts (l1 ++ l2) = Nat.lor (ncuts l1) (ncuts l2) := by
  induction l1 with
  | nil =>
    have e : ncuts ([] : List ℕ) = 0 := rfl
    rw [List.nil_append, e]
    exact (Nat.zero_or _).symm
  | cons a l ih =>
    rw [List.cons_append, ncuts_cons, ih, ncuts_cons]
    exact (Nat.or_assoc _ _ _).symm

theorem cutR_eq (l : List ℕ) : cutR l = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : cutR (a :: l) = Nat.lor (cutR l) (nsep a) := rfl
    rw [e, ih, ncuts_cons]
    exact Nat.or_comm _ _

theorem ncuts_reverse (l : List ℕ) : ncuts l.reverse = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e1 : ncuts [a] = nsep a ||| 0 := rfl
    have e2 : ncuts (a :: l) = nsep a ||| ncuts l := rfl
    rw [List.reverse_cons, ncuts_append, ih, e1, e2]
    change (ncuts l ||| (nsep a ||| 0)) = (nsep a ||| ncuts l)
    rw [Nat.or_zero, Nat.or_comm]

theorem baseOf_map (xs ys zs : List W) :
    baseOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cuts (xs ++ (ys ++ zs))).toNat := by
  rw [← ncuts_map, List.map_append, List.map_append, ncuts_append, ncuts_append]
  unfold baseOf
  rw [cutR_eq, cutR_eq, ncuts_reverse, ncuts_reverse]
  exact Nat.or_assoc _ _ _

theorem opsN_map (a b : W) : opsN a.toNat b.toNat = (ops a b).map BitVec.toNat := by
  simp only [opsN, ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or,
    BitVec.toNat_not]
  rfl

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : len (a :: l) = Nat.succ (len l) := rfl
    rw [e, ih]
    rfl

def insW (w : W) : List W → List W
  | [] => [w]
  | x :: xs => if Nat.ble w.toNat x.toNat = true then w :: x :: xs else x :: insW w xs

theorem insW_map (w : W) (l : List W) :
    (insW w l).map BitVec.toNat = ins w.toNat (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [insW, ins, List.map_cons]
    split_ifs
    · rfl
    · rw [List.map_cons, ih]

theorem insW_perm (w : W) (l : List W) : (insW w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insW]
    split_ifs
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem mem_innerS (pre : List ℕ) (a b : ℕ) (zs : List ℕ) : ∀ ys mid : List ℕ,
    (pre, a, ys.reverse ++ mid, b, zs) ∈ innerS pre a (ys ++ b :: zs) mid := by
  intro ys
  induction ys with
  | nil => intro mid; simp [innerS]
  | cons y ys ih =>
    intro mid
    simp only [List.cons_append, innerS, List.reverse_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (ih (y :: mid))

theorem mem_outerS (a b : ℕ) (ys zs : List ℕ) : ∀ xs pre : List ℕ,
    (xs.reverse ++ pre, a, ys.reverse, b, zs) ∈ outerS (xs ++ a :: (ys ++ b :: zs)) pre := by
  intro xs
  induction xs with
  | nil =>
    intro pre
    simp only [List.nil_append, List.reverse_nil, outerS]
    exact List.mem_append_left _ (by simpa using mem_innerS pre a b zs ys [])
  | cons x xs ih =>
    intro pre
    simp only [List.cons_append, outerS, List.reverse_cons, List.append_assoc]
    exact List.mem_append_right _ (ih (x :: pre))

theorem split_two {α : Type} {a b : α} {l : List α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (∃ xs ys zs, l = xs ++ a :: (ys ++ b :: zs)) ∨ (∃ xs ys zs, l = xs ++ b :: (ys ++ a :: zs)) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨s1, s2, rfl⟩ := List.append_of_mem h
    exact .inr ⟨s1, s2, t, by simp⟩
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h.symm hne
    · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem h
      exact .inl ⟨s, t1, t2, rfl⟩

theorem nisGoal_goal {g : W} (hg : g = goal ∨ g = ~~~goal) : nisGoal [g.toNat] = true := by
  rcases hg with rfl | rfl <;> decide +kernel

theorem mem_kids0 {base w : ℕ} {r : List ℕ} (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kids0 base r w := by
  unfold kids0
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG1 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_left _ ?_
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG2 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true) :
    ins w (ins a r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG3 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true) :
    ins w (ins b r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG4 {extra a b sa sb base w : ℕ} {r : List ℕ} (h : Nat.ble 2 extra = true) :
    ins w (ins a (ins b r)) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsL {k : ℕ} {wsN : List ℕ} {t : Split} {w : ℕ} {c : List ℕ}
    (ht : t ∈ outerS wsN []) (hw : w ∈ opsN t.2.1 t.2.2.2.1)
    (h0 : Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w)
    (hG : ¬ Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kidsG (Nat.sub (Nat.succ (Nat.succ k)) (len wsN)) t.2.1 t.2.2.2.1 (nsep t.2.1)
        (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w) :
    c ∈ kidsL k wsN := by
  unfold kidsL
  split_ifs with hd
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, h0 hd⟩⟩
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, hG hd⟩⟩

theorem guard1 {z : W} {r : List W} (h : cuts (z :: r) = -1) :
    Nat.beq (Nat.lor (nsep z.toNat) (cuts r).toNat) M60 = true := by
  rw [cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, ← nsep_toNat, negOne60] at e
  exact beq_of_eq e

theorem guard2 {z a : W} {r : List W} (h : cuts (z :: a :: r) = -1) :
    Nat.beq (Nat.lor (Nat.lor (nsep z.toNat) (cuts r).toNat) (nsep a.toNat)) M60 = true := by
  rw [cuts_cons, cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, BitVec.toNat_or, ← nsep_toNat, ← nsep_toNat, negOne60] at e
  refine beq_of_eq (Eq.trans ?_ e)
  change (nsep z.toNat ||| (cuts r).toNat ||| nsep a.toNat) =
    (nsep z.toNat ||| (nsep a.toNat ||| (cuts r).toNat))
  rw [Nat.or_assoc, Nat.or_comm (cuts r).toNat]

theorem child_of_split {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws xs ys zs : List W}
    {a b z : W} {needed : Finset W} (hn : ws.Nodup)
    (hsplit : ws = xs ++ a :: (ys ++ b :: zs)) (hz : z ∈ basicOps a b) (hout : z ∉ ws.toFinset)
    (hs : ws.toFinset = insert a (insert b needed))
    (tail : live basicOps g k (insert z needed)) :
    ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  have p1 : (xs ++ a :: (ys ++ b :: zs)).Perm (a :: (xs ++ (ys ++ b :: zs))) := List.perm_middle
  have p2 : (xs ++ (ys ++ b :: zs)).Perm (b :: (xs ++ (ys ++ zs))) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle
  have perm : ws.Perm (a :: b :: (xs ++ (ys ++ zs))) := hsplit ▸ p1.trans (p2.cons a)
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hs
  have hznew : z ∉ kept := by
    intro hu
    apply hout
    rw [hs]
    exact Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
  have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : live basicOps g k (z :: kept).toFinset := by
    simpa [hfin] using tail
  have hc := live_card hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
  have hcut := cuts_full hg hl2
  have hlen2 := perm.length_eq
  simp only [List.length_cons] at hlen2
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++
      a.toNat :: (ys.map BitVec.toNat ++ b.toNat :: zs.map BitVec.toNat) := by
    rw [hsplit]
    simp
  have ht := mem_outerS a.toNat b.toNat (ys.map BitVec.toNat) (zs.map BitVec.toNat)
    (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hzN : z.toNat ∈ opsN a.toNat b.toNat := by
    rw [opsN_map]
    exact List.mem_map_of_mem (List.mem_toFinset.mp hz)
  have hr : rOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse
      (zs.map BitVec.toNat) = (xs ++ (ys ++ zs)).map BitVec.toNat := by
    simp [rOf]
  have hbase := baseOf_map xs ys zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by
    rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (z :: kept)) :
      cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_, ?_⟩
    · rw [hp.length_eq, List.length_cons]
      exact hc
    · have e : cW.toFinset = (z :: kept).toFinset := List.toFinset_eq_of_perm _ _ hp
      rw [e]
      exact hl2
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨insW z (xs ++ (ys ++ zs)), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2.1,
      (live_of _ (insW_perm _ _)).2.2, ?_⟩
    rw [insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro _
      simp only [hr, hbase]
      exact mem_kids0 (guard1 hcut)
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG1 (guard1 hcut)
  · have hp : (insW z (insW a (xs ++ (ys ++ zs)))).Perm (z :: a :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG2 (guard2 hcut)
  · have hp : (insW z (insW b (xs ++ (ys ++ zs)))).Perm (z :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG3 (guard2 hcut)
  · have hp : (insW z (insW a (insW b (xs ++ (ys ++ zs))))).Perm
        (z :: a :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans (((insW_perm _ _).trans ((insW_perm _ _).cons a)).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map, insW_map]
    simp only [List.length_cons] at hc
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      omega
    · intro _
      simp only [hr]
      refine mem_kidsG4 ?_
      rw [hlenN]
      apply Nat.ble_eq_true_of_le
      change 2 ≤ k + 2 - ws.length
      omega

theorem child_exists {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (hn : ws.Nodup) (hl : live basicOps g (k + 1) ws.toFinset) :
    ws = [g] ∨ ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  rcases first_live hl with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact .inl (singleton_list hn done)
  · right
    rcases split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab with
      ⟨xs, ys, zs, e⟩ | ⟨xs, ys, zs, e⟩
    · exact child_of_split hg hn e hz hout hs tail
    · exact child_of_split hg hn e (ops_swap a b ▸ hz) hout
        (by rw [hs, Finset.insert_comm]) tail

theorem nopt_complete {g : W} (hg : g = goal ∨ g = ~~~goal) : ∀ (k : ℕ) (ws : List W),
    ws.Nodup → live basicOps g k ws.toFinset → nopt k (ws.map BitVec.toNat) = true := by
  intro k
  induction k with
  | zero =>
    intro ws hn h
    have e := singleton_list hn h
    rw [e]
    exact nisGoal_goal hg
  | succ k ih =>
    intro ws hn hl
    rw [nopt_succ]
    rcases child_exists hg hn hl with e | ⟨cW, hcn, _, hcl, hmem⟩
    · rw [e]
      have := nisGoal_goal hg
      simp only [List.map_cons, List.map_nil, this, Bool.true_or]
    · have := ih cW hcn hcl
      rw [Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨_, hmem, this⟩)

def rootsN (n : ℕ) (insN : List ℕ) : List (List ℕ) :=
  insN.sublists.filter (fun ws => Nat.ble ws.length (n + 1) && Nat.beq (ncuts ws) M60)

def allKids (m : ℕ) (insN : List ℕ) : List (List ℕ) := (rootsN (m + 1) insN).flatMap (kidsL m)

def isort (l : List ℕ) : List ℕ := l.foldr ins []

def sortK (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih (fun s => frc x (fun x2 => insK x2 s k))) l k

theorem sortK_eq (l : List ℕ) : ∀ k : List ℕ → Bool, sortK l k = k (isort l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : sortK (x :: xs) k = sortK xs (fun s => frc x (fun x2 => insK x2 s k)) := rfl
    rw [e, ih, frc_eq, insK_eq]
    rfl

def isortW (l : List W) : List W := l.foldr insW []

theorem isortW_map (l : List W) :
    (isortW l).map BitVec.toNat = isort (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have e1 : isortW (x :: xs) = insW x (isortW xs) := rfl
    have e2 : isort (x.toNat :: xs.map BitVec.toNat) =
        ins x.toNat (isort (xs.map BitVec.toNat)) := rfl
    rw [List.map_cons, e1, e2, insW_map, ih]

theorem isortW_perm (l : List W) : (isortW l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (insW_perm x (isortW xs)).trans (ih.cons x)

def dead (m : ℕ) (c : List ℕ) : Bool := sortK c (fun c2 => Bool.rec true false (nopt m c2))

theorem dead_eq (m : ℕ) (c : List ℕ) : dead m c = !nopt m (isort c) := by
  unfold dead
  rw [sortK_eq, brec]
  cases nopt m (isort c) <;> rfl

theorem refute (m : ℕ) (inputs : List W) (hnd : inputs.Nodup)
    (h0 : (rootsN (m + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)
    (hk : (allKids m (inputs.map BitVec.toNat)).all (dead m) = true) :
    ∀ t, t = goal ∨ t = ~~~goal → build basicOps t (m + 1) inputs.toFinset → False := by
  intro g hg hb
  classical
  obtain ⟨s, hs, hl⟩ := compress hb
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd2 : ws.Nodup := hnd.filter _
  have hl2 : live basicOps g (m + 1) ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl2
  rw [List.toFinset_card_of_nodup hnd2] at sz
  have hroot : ws.map BitVec.toNat ∈ rootsN (m + 1) (inputs.map BitVec.toNat) := by
    unfold rootsN
    refine List.mem_filter.mpr ⟨List.mem_sublists.mpr ((List.filter_sublist).map _), ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply Nat.ble_eq_true_of_le
      rw [List.length_map]
      exact sz
    · rw [ncuts_map, cuts_full hg hl2, negOne60]
      exact Nat.beq_refl _
  rcases child_exists hg hnd2 hl2 with e | ⟨cW, hcn, _, hcl, hmem⟩
  · have h1 := List.all_eq_true.mp h0 _ hroot
    rw [e] at h1
    have h2 := nisGoal_goal hg
    simp only [List.map_cons, List.map_nil, h2] at h1
    exact absurd h1 (by decide)
  · have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem⟩)
    have hp := isortW_perm cW
    have e : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hp
    have run := nopt_complete hg m (isortW cW) (hp.nodup_iff.mpr hcn) (e ▸ hcl)
    rw [isortW_map] at run
    rw [dead_eq, run] at hd
    exact absurd hd (by decide)

theorem all_chunk {α : Type} (p : α → Bool) (l : List α) (i n : ℕ)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop (i + n)).all p = true) :
    (l.drop i).all p = true := by
  have e : (l.drop i).take n ++ l.drop (i + n) = l.drop i := by
    rw [← List.drop_drop]
    exact List.take_append_drop n (l.drop i)
  rw [← e, List.all_append, h1, h2]
  rfl

end Bridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 272 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 272)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 272) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 272) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 272) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#272)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩
def inputs : List W := [(((0xbbaa <<< 64 ||| 0x548da40da03ffff8) <<< 64 ||| 0x3fffffffc384382a) <<< 128 ||| (0xaa54892409203dee <<< 64 ||| 0xf03f776edd838438)), (((0x999b <<< 64 ||| 0x324492a4923fffff) <<< 64 ||| 0xfffff0e1c07c0799) <<< 128 ||| (0x99324492a4923bdd <<< 64 ||| 0xefb6eed0e1c07c07)), (((0x8787 <<< 64 ||| 0xe238e63897e0fff) <<< 64 ||| 0xf878701fc003ff87) <<< 128 ||| (0x870e238e6389760f <<< 64 ||| 0xdf6878701fc003ff)), ((((0xc4 <<< 64 ||| 0x7fabf27ff27fffff) <<< 64 ||| 0xfff807f0003fffff) <<< 8) <<< 128 ||| (0x7f01e07e00782fbb <<< 64 ||| 0xbed807f0003bf7be)), (((0xe675 <<< 64 ||| 0xfffb7ffb7fffff07) <<< 64 ||| 0xf8000fffffffff80) <<< 128 ||| (0xffe001e0071f77 <<< 64 ||| 0x5f8000dfbf76f75)), ((((0xff <<< 64 ||| 0xfcfdffffffffc1ff) <<< 8) <<< 64 ||| 0x7ffffffffffff80) <<< 128 ||| (0x1fffe000c0ff <<< 64 ||| 0x5ddfbb76edaef)), (((0xffff <<< 64 ||| 0xffffffffffc000ff) <<< 64 ||| 0xffffffffffffff80) <<< 128 ||| (0x1fffc000 <<< 64 ||| 0x7bfbbbb76eddbddb))]

def complementInputs : List W := inputs.map (fun w => ~~~w)

def targetFun (x : Fin 7 → Bool) : Bool :=
  decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i + 1) 0) false = true)

set_option maxRecDepth 100000 in
theorem sample_rows : ∀ j : Fin 272,
    targetFun (fun i => (complementInputs.getD i.val 0)[j.val]) = (~~~goal)[j.val] := by
  decide +kernel

theorem bound_from_impossible (n : ℕ)
    (impossible : ∀ t, t = goal ∨ t = ~~~goal → build basicOps t n inputs.toFinset → False)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = targetFun x) :
    n < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ complementInputs, holds inputs.toFinset u := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    exact .inr (.inr ⟨w, List.mem_toFinset.mpr hw, .inr rfl⟩)
  have evaluate (k : Fin 272) :
      (gs.foldl step (complementInputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 7) : Bool := bit k (complementInputs.getD i.val 0)
    have width : complementInputs.length = 7 := rfl
    have same : List.ofFn x = complementInputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < complementInputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (complementInputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample_rows k
  obtain ⟨t,ht,run⟩ := compile gs o hg complementInputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact impossible t ht (lift low run)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem roots_ok :
    (rootsN (8 + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 0).take 11).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 11).take 11).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_2 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 22).take 7).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_3 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 29).take 9).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_4 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 38).take 9).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 47).take 11).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 58).take 9).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 67).take 9).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 76).take 11).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9 :
    ((allKids 8 (inputs.map BitVec.toNat)).drop 87).all (dead 8) = true := by
  decide +kernel

theorem kids_ok : (allKids 8 (inputs.map BitVec.toNat)).all (dead 8) = true :=
  all_chunk _ _ 0 11 part_0 (all_chunk _ _ 11 11 part_1 (all_chunk _ _ 22 7 part_2 (all_chunk _ _ 29 9 part_3 (all_chunk _ _ 38 9 part_4 (all_chunk _ _ 47 11 part_5 (all_chunk _ _ 58 9 part_6 (all_chunk _ _ 67 9 part_7 (all_chunk _ _ 76 11 part_8 (part_9)))))))))

theorem no_d9_binary (t : W) (ht : t = goal ∨ t = ~~~goal)
    (run : build basicOps t 9 inputs.toFinset) : False :=
  refute 8 inputs (by decide) roots_ok kids_ok t ht run

def wgates : List Gate :=
  [⟨.or, [2, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [16, 15]⟩]

def wout : ℕ := 17

theorem witness_fits : ∀ g ∈ wgates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  simp [wgates]

set_option maxRecDepth 32000 in
theorem witness_eval : ∀ x : Fin 7 → Bool, Circuit.eval ⟨wgates, wout⟩ (List.ofFn x) = targetFun x := by
  decide +kernel

end PEqualNP.Outside.L_meta_120940.Minor

namespace PEqualNP.Outside.L_meta_120940.Minor
theorem predecessor : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o fits _ computes
  by_cases hasNot : ∃ g ∈ gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not
  · obtain ⟨g, mem, op⟩ := hasNot
    have short : PEqualNP.Outside.L_meta_120940.Minor.binaryCost gates < gates.length :=
      (List.length_filter_lt_length_iff_exists
        (p := PEqualNP.Outside.L_meta_120940.Minor.isBinary)).mpr
        ⟨g, mem, by simp [PEqualNP.Outside.L_meta_120940.Minor.isBinary, op]⟩
    have bound := PEqualNP.Outside.L_meta_120940.Minor.bound_from_impossible
      9 PEqualNP.Outside.L_meta_120940.Minor.no_d9_binary gates o fits computes
    refine ⟨PEqualNP.Outside.L_meta_120940.Minor.wgates, PEqualNP.Outside.L_meta_120940.Minor.wout, PEqualNP.Outside.L_meta_120940.Minor.witness_fits, ?_, PEqualNP.Outside.L_meta_120940.Minor.witness_eval⟩
    change 11 ≤ gates.length
    omega
  · refine ⟨gates, o, ?_, Nat.le_refl _, computes⟩
    intro g mem
    obtain ⟨op, cap⟩ := fits g mem
    exact ⟨op.elim Or.inl (fun h => h.elim Or.inr (fun eq => (hasNot ⟨g, mem, eq⟩).elim)), cap⟩

end PEqualNP.Outside.L_meta_120940.Minor

namespace PEqualNP.Outside.L_meta_120940.TwinRestriction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def gateValue (values : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => values.getD i false)

private def evalGates (gs : List Gate) (values : List Bool) : List Bool :=
  gs.foldl (fun values g => values ++ [gateValue values g]) values

def inverter (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

private def zeroReader (pin : ℕ) (g : Gate) : Bool := match g.op with
  | .and | .or => g.inputs.contains pin
  | _ => false

private def rewire (nilRef : ℕ) (refs : List ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map fun i => refs.getD i nilRef⟩

private def aliasRef (pin nilRef : ℕ) (refs : List ℕ) (g : Gate) : ℕ :=
  match g.op with
  | .or =>
    match g.inputs.filter (· != pin) with
    | [] => nilRef
    | i :: _ => refs.getD i nilRef
  | _ => nilRef

private def restrictGates (pin nilRef next : ℕ) (refs : List ℕ) :
    List Gate → List Gate × List ℕ
  | [] => ([], refs)
  | g :: gs =>
    if zeroReader pin g then
      restrictGates pin nilRef next (refs ++ [aliasRef pin nilRef refs g]) gs
    else
      let tail := restrictGates pin nilRef (next+1) (refs ++ [next]) gs
      (rewire nilRef refs g :: tail.1, tail.2)

private theorem snoc_read {α : Type*} (xs : List α) (a d : α) (i : ℕ) :
    (xs ++ [a]).getD i d = if i = xs.length then a else xs.getD i d := by
  by_cases hi : i < xs.length
  · rw [List.getD_append _ _ _ _ hi, if_neg (Nat.ne_of_lt hi)]
  · by_cases he : i = xs.length
    · subst i
      rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)]
      simp
    · have hlen : (xs ++ [a]).length ≤ i := by simp; omega
      rw [if_neg he, List.getD_eq_default _ _ hlen, List.getD_eq_default _ _ (by omega)]

private def Trace (nilRef : ℕ) (refs : List ℕ) (orig reduced : List Bool) : Prop :=
  refs.length = orig.length ∧
    (∀ r ∈ refs, r < reduced.length ∨ r = nilRef) ∧
    ∀ i, orig.getD i false = reduced.getD (refs.getD i nilRef) false

private theorem traced_ref {nilRef : ℕ} {refs : List ℕ} {orig reduced : List Bool}
    (h : Trace nilRef refs orig reduced) (i : ℕ) :
    refs.getD i nilRef < reduced.length ∨ refs.getD i nilRef = nilRef := by
  by_cases hi : i < refs.length
  · rw [List.getD_eq_get refs nilRef (⟨i, hi⟩ : Fin refs.length)]
    exact h.2.1 _ (List.get_mem _ _)
  · rw [List.getD_eq_default refs nilRef (by omega)]
    exact Or.inr rfl

private theorem extend_trace {nilRef slot : ℕ} {refs : List ℕ}
    {orig reduced extended : List Bool} {b : Bool}
    (h : Trace nilRef refs orig reduced) (len : reduced.length ≤ extended.length)
    (hn : extended.length ≤ nilRef)
    (keep : ∀ i < reduced.length, extended.getD i false = reduced.getD i false)
    (hs : slot < extended.length ∨ slot = nilRef)
    (val : extended.getD slot false = b) :
    Trace nilRef (refs ++ [slot]) (orig ++ [b]) extended := by
  refine ⟨by simp [h.1], ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (h.2.1 r hr).imp (fun l => l.trans_le len) id
    · simpa using (List.mem_singleton.mp hr).symm ▸ hs
  · intro i
    rw [snoc_read, snoc_read, h.1]
    by_cases hi : i = orig.length
    · rw [if_pos hi, if_pos hi]
      exact val.symm
    · rw [if_neg hi, if_neg hi, h.2.2]
      rcases traced_ref h i with lt | eq
      · exact (keep _ lt).symm
      · rw [eq, List.getD_eq_default _ _ hn,
          List.getD_eq_default _ _ (len.trans hn)]

private theorem alias_in_range {pin nilRef : ℕ} {refs : List ℕ} {orig reduced : List Bool}
    (h : Trace nilRef refs orig reduced) (g : Gate) :
    aliasRef pin nilRef refs g < reduced.length ∨ aliasRef pin nilRef refs g = nilRef := by
  unfold aliasRef
  split
  · split
    · exact Or.inr rfl
    · exact traced_ref h _
  all_goals exact Or.inr rfl

private theorem alias_correct {pin nilRef : ℕ} {refs : List ℕ} {orig reduced : List Bool}
    (h : Trace nilRef refs orig reduced) (hn : reduced.length ≤ nilRef)
    (fixed : orig.getD pin false = false) {g : Gate}
    (fan : g.inputs.length ≤ 2) (skip : zeroReader pin g = true) :
    reduced.getD (aliasRef pin nilRef refs g) false = gateValue orig g := by
  have falseValue := List.getD_eq_default reduced false hn
  have lookup i := (h.2.2 i).symm
  obtain ⟨op, inputs⟩ := g
  cases op
  · have pin_mem : pin ∈ inputs := by simpa [zeroReader] using skip
    have hf : false ∈ inputs.map (fun i => orig.getD i false) :=
      List.mem_map.mpr ⟨pin, pin_mem, fixed⟩
    change reduced.getD nilRef false = (inputs.map (fun i => orig.getD i false)).all id
    rw [falseValue]
    cases hall : (inputs.map (fun i => orig.getD i false)).all id
    · rfl
    · exact (Bool.false_ne_true ((List.all_eq_true.mp hall) _ hf)).elim
  · cases inputs with
    | nil => simp [zeroReader] at skip
    | cons a rest =>
      cases rest with
      | nil =>
        have ha : a = pin := by simpa [zeroReader, eq_comm] using skip
        subst a
        have ref : aliasRef pin nilRef refs ⟨.or,[pin]⟩ = nilRef := by simp [aliasRef]
        rw [ref]
        change reduced.getD nilRef false = (orig.getD pin false || false)
        rw [falseValue, fixed]
        rfl
      | cons b rest =>
        have hr : rest = [] := by
          change (a :: b :: rest).length ≤ 2 at fan
          simp only [List.length_cons] at fan
          exact List.length_eq_zero_iff.mp (by omega)
        subst rest
        by_cases ha : a = pin
        · subst a
          by_cases hb : b = pin
          · subst b
            have ref : aliasRef pin nilRef refs ⟨.or,[pin,pin]⟩ = nilRef := by simp [aliasRef]
            rw [ref]
            change reduced.getD nilRef false =
              (orig.getD pin false || (orig.getD pin false || false))
            rw [falseValue, fixed]
            rfl
          · have e : aliasRef pin nilRef refs ⟨.or,[pin,b]⟩ = refs.getD b nilRef := by
              simp [aliasRef, hb]
            rw [e, lookup]
            change orig.getD b false = (orig.getD pin false || (orig.getD b false || false))
            rw [fixed, Bool.false_or, Bool.or_false]
        · have hm : pin ∈ [a,b] := by simpa [zeroReader] using skip
          have hb : b = pin := by
            rcases List.mem_cons.mp hm with equal | last
            · exact (ha equal.symm).elim
            · exact (List.mem_singleton.mp last).symm
          subst b
          have e : aliasRef pin nilRef refs ⟨.or,[a,pin]⟩ = refs.getD a nilRef := by
            simp [aliasRef, ha]
          rw [e, lookup]
          change orig.getD a false = (orig.getD a false || (orig.getD pin false || false))
          rw [fixed, Bool.or_false, Bool.or_false]
  all_goals simp [zeroReader] at skip

private theorem rewire_correct {nilRef : ℕ} {refs : List ℕ} {orig reduced : List Bool}
    (h : Trace nilRef refs orig reduced) (g : Gate) :
    gateValue reduced (rewire nilRef refs g) = gateValue orig g := by
  unfold gateValue rewire
  simp only [List.map_map, Function.comp_def, ← h.2.2]

set_option maxHeartbeats 1000000 in
private theorem restricted_eval (gs : List Gate) {pin nilRef : ℕ}
    (refs : List ℕ) (orig reduced : List Bool)
    (h : Trace nilRef refs orig reduced) (fixed : orig.getD pin false = false)
    (pinIn : pin < orig.length) (bound : reduced.length + gs.length ≤ nilRef)
    (fan : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    Trace nilRef (restrictGates pin nilRef reduced.length refs gs).2 (evalGates gs orig)
      (evalGates (restrictGates pin nilRef reduced.length refs gs).1 reduced) := by
  induction gs generalizing refs orig reduced with
  | nil => exact h
  | cons g gs ih =>
    have ft : ∀ t ∈ gs, t.inputs.length ≤ 2 := fun t ht => fan t (List.mem_cons_of_mem _ ht)
    have fp : (orig ++ [gateValue orig g]).getD pin false = false := by
      rw [List.getD_append _ _ _ _ pinIn, fixed]
    have pinIn' : pin < (orig ++ [gateValue orig g]).length := by simp; omega
    by_cases skip : zeroReader pin g = true
    · have val := alias_correct h (by simp at bound; omega) fixed (fan g List.mem_cons_self) skip
      have trace' := extend_trace h (le_refl reduced.length)
        (by simp at bound; omega) (fun _ _ => rfl) (alias_in_range h g) val
      simpa only [restrictGates, skip, if_true, evalGates, List.foldl_cons] using
        ih (refs ++ [aliasRef pin nilRef refs g]) (orig ++ [gateValue orig g]) reduced
          trace' fp pinIn' (by simp at bound; omega) ft
    · let val := gateValue reduced (rewire nilRef refs g)
      have val_eq : val = gateValue orig g := rewire_correct h g
      have grow : (reduced ++ [val]).length = reduced.length+1 := by simp
      have tr : Trace nilRef (refs ++ [reduced.length]) (orig ++ [gateValue orig g])
          (reduced ++ [val]) := by
        apply extend_trace h (by rw [grow]; omega) (by rw [grow]; simp at bound; omega)
          (fun i hi => List.getD_append _ _ _ _ hi) (Or.inl (by rw [grow]; omega))
        rw [snoc_read, if_pos rfl, val_eq]
      have rest := ih (refs ++ [reduced.length]) (orig ++ [gateValue orig g])
        (reduced ++ [val]) tr fp pinIn' (by rw [grow]; simp at bound; omega) ft
      rw [restrictGates, if_neg skip]
      simpa only [evalGates, List.foldl_cons, grow, val] using rest

private theorem skip_is_not_inverter {pin : ℕ} {g : Gate}
    (h : zeroReader pin g = true) : inverter g = false := by
  obtain ⟨op, _⟩ := g
  cases op <;> simp_all [inverter, zeroReader]

private theorem restriction_counts (gs : List Gate) (pin nilRef next : ℕ) (refs : List ℕ) :
    let small := (restrictGates pin nilRef next refs gs).1
    small.length + gs.countP (zeroReader pin) = gs.length ∧
      small.countP inverter = gs.countP inverter := by
  induction gs generalizing next refs with
  | nil => simp [restrictGates]
  | cons g gs ih =>
    by_cases skip : zeroReader pin g = true
    · have hn := skip_is_not_inverter skip
      obtain ⟨hsize, hnots⟩ := ih next (refs ++ [aliasRef pin nilRef refs g])
      simp [restrictGates, skip, hn, hnots]
      omega
    · obtain ⟨hsize, hnots⟩ := ih (next+1) (refs ++ [next])
      have rn : inverter (rewire nilRef refs g) = inverter g := rfl
      constructor
      · simp only [restrictGates, if_neg skip, List.length_cons, List.countP_cons]
        simp [skip]
        omega
      · simp only [restrictGates, if_neg skip, List.countP_cons, rn, hnots]

private theorem restriction_legal (gs : List Gate) (pin nilRef next : ℕ) (refs : List ℕ)
    (legal : FanInTwo ⟨gs,0⟩) :
    FanInTwo ⟨(restrictGates pin nilRef next refs gs).1,0⟩ := by
  induction gs generalizing next refs with
  | nil => simpa [restrictGates] using legal
  | cons g gs ih =>
    have rest : FanInTwo ⟨gs,0⟩ := fun t ht => legal t (List.mem_cons_of_mem _ ht)
    by_cases skip : zeroReader pin g = true
    · simpa [restrictGates, skip] using ih next (refs ++ [aliasRef pin nilRef refs g]) rest
    · intro t ht
      have ht' : t ∈ rewire nilRef refs g :: (restrictGates pin nilRef (next+1) (refs ++ [next]) gs).1 := by
        simpa only [restrictGates, if_neg skip] using ht
      rcases List.mem_cons.mp ht' with rfl | ht
      · obtain ⟨op,cap⟩ := legal g List.mem_cons_self
        exact ⟨op, by simpa [rewire] using cap⟩
      · exact ih (next+1) (refs ++ [next]) rest t ht

private theorem inv_true (g : Gate) : inverter g = true ↔ g.op = .not := by
  obtain ⟨op, ins⟩ := g
  cases op <;> simp [inverter]

private theorem and_or_order (g : Gate) (low high : List Bool)
    (op : g.op = .and ∨ g.op = .or)
    (bound : ∀ i ∈ g.inputs, low.getD i false ≤ high.getD i false) :
    gateValue low g ≤ gateValue high g := by
  apply Bool.le_iff_imp.mpr
  rcases g with ⟨operation, ins⟩
  rcases op with h | h <;> change operation = _ at h <;> subst operation
  · intro yes
    apply List.all_eq_true.mpr
    intro b member
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
    apply (Bool.le_iff_imp.mp (bound i hi))
    exact List.all_eq_true.mp yes _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
  · intro yes
    obtain ⟨b, member, hb⟩ := List.any_eq_true.mp yes
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
    exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨i,hi,rfl⟩,
      (Bool.le_iff_imp.mp (bound i hi)) hb⟩

private theorem inverter_order (g : Gate) (low high : List Bool) (isNot : g.op = .not)
    (bound : ∀ i, low.getD i false ≤ high.getD i false) :
    gateValue high g ≤ gateValue low g := by
  obtain ⟨op, ins⟩ := g
  change op = .not at isNot
  subst op
  cases ins with
  | nil => rfl
  | cons i rest =>
    change Bool.not (high.getD i false) ≤ Bool.not (low.getD i false)
    have flips : ∀ a b : Bool, a ≤ b → Bool.not b ≤ Bool.not a := by decide
    exact flips _ _ (bound i)

private def ReadOrder (usable : ℕ → Prop) (a b : List Bool) : Prop :=
  a.length = b.length ∧ ∀ i, usable i → a.getD i false ≤ b.getD i false

private theorem append_order {usable : ℕ → Prop} {a b : List Bool} {x y : Bool}
    (h : ReadOrder usable a b) (step : x ≤ y) :
    ReadOrder usable (a ++ [x]) (b ++ [y]) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i hi
  rw [snoc_read, snoc_read, h.1]
  split
  · exact step
  · exact h.2 i hi

private theorem only_and_or {gs : List Gate}
    (basis : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (no : gs.countP inverter = 0) :
    ∀ g ∈ gs, g.op = .and ∨ g.op = .or := by
  intro g hg
  rcases basis g hg with op | op | op
  · exact Or.inl op
  · exact Or.inr op
  · have positive := List.countP_pos_iff.mpr ⟨g,hg,(inv_true g).mpr op⟩
    omega

private theorem fold_order (gs : List Gate) (usable : ℕ → Prop) (low high : List Bool)
    (basis : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (reads : ∀ g ∈ gs, ∀ i ∈ g.inputs, usable i) (start : ReadOrder usable low high) :
    ReadOrder usable (evalGates gs low) (evalGates gs high) := by
  induction gs generalizing low high with
  | nil => exact start
  | cons g gs ih =>
    have val := and_or_order g low high (basis g List.mem_cons_self)
      (fun i hi => start.2 i (reads g List.mem_cons_self i hi))
    exact ih (low ++ [gateValue low g]) (high ++ [gateValue high g])
      (fun t ht => basis t (List.mem_cons_of_mem _ ht))
      (fun t ht => reads t (List.mem_cons_of_mem _ ht))
      (append_order start val)

private theorem fold_preserves_input (gs : List Gate) (inputs : List Bool) {i : ℕ}
    (hi : i < inputs.length) :
    (evalGates gs inputs).getD i false = inputs.getD i false := by
  induction gs generalizing inputs with
  | nil => rfl
  | cons g gs ih =>
    change (evalGates gs (inputs ++ [gateValue inputs g])).getD i false = _
    rw [ih _ (by simp; omega), List.getD_append _ _ _ _ hi]

private theorem no_reader_order (gs : List Gate) (pin : ℕ) (low high : List Bool)
    (basis : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (one : gs.countP inverter = 1)
    (none : ∀ g ∈ gs, zeroReader pin g = false)
    (forward : ReadOrder (fun _ => True) low high)
    (reverse : ReadOrder (· ≠ pin) high low) :
    ReadOrder (· ≠ pin) (evalGates gs high) (evalGates gs low) := by
  have pos : 0 < gs.countP inverter := by omega
  obtain ⟨inv, member, isInv⟩ := List.countP_pos_iff.mp pos
  obtain ⟨beginning, last, rfl⟩ := List.append_of_mem member
  have bl : ∀ g ∈ beginning, g.op = .and ∨ g.op = .or ∨ g.op = .not :=
    fun g hg => basis g (List.mem_append_left _ hg)
  have br : ∀ g ∈ last, g.op = .and ∨ g.op = .or ∨ g.op = .not :=
    fun g hg => basis g (List.mem_append_right _ (List.mem_cons_of_mem _ hg))
  have counts : beginning.countP inverter = 0 ∧ last.countP inverter = 0 := by
    rw [List.countP_append, List.countP_cons] at one
    simp only [isInv, if_true] at one
    omega
  have goodL := only_and_or bl counts.1
  have goodR := only_and_or br counts.2
  have forbids (g : Gate) (mem : g ∈ beginning ++ inv :: last)
      (ao : g.op = .and ∨ g.op = .or) (i : ℕ) (hi : i ∈ g.inputs) : i ≠ pin := by
    intro eq
    subst i
    have seen := none g mem
    rcases g with ⟨op, ins⟩
    rcases ao with equal | equal <;> change op = _ at equal <;> subst op <;>
      simp_all [zeroReader]
  have lohi := fold_order beginning (fun _ => True) low high goodL (fun _ _ _ _ => trivial) forward
  have hilo := fold_order beginning (· ≠ pin) high low goodL
    (fun g mem i hi => forbids g (List.mem_append_left _ mem) (goodL g mem) i hi) reverse
  have neg := inverter_order inv (evalGates beginning low) (evalGates beginning high)
    ((inv_true inv).mp isInv) (fun i => lohi.2 i trivial)
  have core := fold_order last (· ≠ pin) _ _ goodR
    (fun g mem i hi => forbids g (List.mem_append_right _ (List.mem_cons_of_mem _ mem)) (goodR g mem) i hi)
    (append_order hilo neg)
  simpa only [evalGates, List.foldl_append, List.foldl_cons] using core

def pad {n m : Nat} (pin : Fin n) (v : Fin n → Fin m) (x : Fin m → Bool) (i : Fin n) : Bool :=
  if i = pin then false else x (v i)

private def initialRefs {n m : Nat} (pin : Fin n) (v : Fin n → Fin m) (nilRef : Nat) : List Nat :=
  List.ofFn fun i => if i = pin then nilRef else (v i).val

private theorem readFn {n : Nat} {α : Type*} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt)]
  simp

private theorem initial_trace {n m : Nat} (pin : Fin n) (v : Fin n → Fin m) (nilRef : Nat)
    (hn : m ≤ nilRef) (x : Fin m → Bool) :
    Trace nilRef (initialRefs pin v nilRef) (List.ofFn (pad pin v x)) (List.ofFn x) := by
  refine ⟨by simp [initialRefs], ?_, ?_⟩
  · intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    split <;> first | exact Or.inr rfl | exact Or.inl (by simpa using (v i).isLt)
  · intro j
    by_cases hj : j < n
    · let i : Fin n := ⟨j,hj⟩
      change (List.ofFn (pad pin v x)).getD i.val false = (List.ofFn x).getD ((initialRefs pin v nilRef).getD i.val nilRef) false
      rw [readFn,initialRefs,readFn]
      by_cases hi : i = pin
      · simp only [pad,hi,if_pos]
        rw [List.getD_eq_default _ _ (by simpa using hn)]
      · simp only [pad,hi,if_false,readFn]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default (initialRefs pin v nilRef) _ (by simp [initialRefs]; omega), List.getD_eq_default _ _ (by simpa using hn)]

def restrictTo {n m : Nat} (pin : Fin n) (v : Fin n → Fin m) (C : Circuit) : Circuit :=
  let missing := m + C.gates.length
  let result := restrictGates pin.val missing m (initialRefs pin v missing) C.gates
  ⟨result.1,result.2.getD C.output missing⟩

theorem eval {n m : Nat} (pin : Fin n) (v : Fin n → Fin m) (C : Circuit) (legal : FanInTwo C)
    (x : Fin m → Bool) : (restrictTo pin v C).eval (List.ofFn x) = C.eval (List.ofFn (pad pin v x)) := by
  have fixed : (List.ofFn (pad pin v x)).getD pin.val false = false := by rw [readFn]; simp [pad]
  have result := restricted_eval C.gates (initialRefs pin v (m+C.gates.length))
    (List.ofFn (pad pin v x)) (List.ofFn x) (initial_trace pin v _ (by omega) x) fixed
    (by simpa using pin.isLt) (by simp) (fun g hg => (legal g hg).2)
  simpa only [List.length_ofFn, restrictTo, Circuit.eval, Circuit.wires, evalGates, gateValue] using (result.2.2 C.output).symm

theorem fan {n m : Nat} (pin : Fin n) (v : Fin n → Fin m) (C : Circuit) (legal : FanInTwo C) :
    FanInTwo (restrictTo pin v C) :=
  restriction_legal C.gates pin.val (m+C.gates.length) m (initialRefs pin v (m+C.gates.length)) legal

theorem notCount {n m : Nat} (pin : Fin n) (v : Fin n → Fin m) (C : Circuit) :
    (restrictTo pin v C).gates.countP inverter = C.gates.countP inverter :=
  (restriction_counts C.gates pin.val (m+C.gates.length) m (initialRefs pin v (m+C.gates.length))).2

private theorem inputOrder {n : Nat} (a b : Fin n → Bool) (p : Nat → Prop)
    (hab : ∀ i : Fin n, p i.val → a i ≤ b i) : ReadOrder p (List.ofFn a) (List.ofFn b) := by
  refine ⟨by simp,?_⟩
  intro i hi
  by_cases h : i < n
  · exact (readFn a ⟨i,h⟩ false).symm ▸ (readFn b ⟨i,h⟩ false).symm ▸ hab ⟨i,h⟩ hi
  · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega)]

theorem smaller {n m : Nat} (pin : Fin n) (v : Fin n → Fin m) (C : Circuit) (legal : FanInTwo C)
    (one : C.gates.countP inverter ≤ 1) (lo hi apart : Fin n → Bool)
    (up : ∀ i, lo i ≤ hi i) (same : ∀ i, i ≠ pin → lo i = hi i)
    (rises : ¬ C.eval (List.ofFn hi) ≤ C.eval (List.ofFn lo))
    (other : C.eval (List.ofFn apart) ≠ apart pin) :
    (restrictTo pin v C).gates.length < C.gates.length := by
  have ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or ∨ g.op = .not := by
    intro g hg
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using (legal g hg).1
  have count := (restriction_counts C.gates pin.val (m+C.gates.length) m (initialRefs pin v (m+C.gates.length))).1
  change (restrictTo pin v C).gates.length + C.gates.countP (zeroReader pin.val) = C.gates.length at count
  by_contra! bad
  have zero : C.gates.countP (zeroReader pin.val) = 0 := by omega
  have none : ∀ g ∈ C.gates, zeroReader pin.val g = false := by
    intro g hg
    apply Bool.eq_false_iff.mpr
    exact (List.countP_eq_zero.mp zero) _ hg
  have rev := inputOrder hi lo (fun i => i ≠ pin.val) (fun i h => by rw [same i (fun e => h (congrArg Fin.val e))])
  have ordered : ReadOrder (· ≠ pin.val) (evalGates C.gates (List.ofFn hi)) (evalGates C.gates (List.ofFn lo)) := by
    by_cases h : C.gates.countP inverter = 0
    · apply fold_order _ _ _ _ (only_and_or ops h) _ rev
      intro g hg i hi'
      intro eq
      subst i
      have ng := none g hg
      obtain ha | ha := only_and_or ops h g hg <;> cases g with | mk op ins =>
        change op = _ at ha; subst op; simp_all [zeroReader]
    · exact no_reader_order C.gates pin.val _ _ ops (by omega) none (inputOrder lo hi _ (fun i _ => up i)) rev
  have out : C.output ≠ pin.val := by
    intro eq
    apply other
    change (evalGates C.gates (List.ofFn apart)).getD C.output false = _
    rw [eq,fold_preserves_input _ _ (by simpa using pin.isLt),readFn]
  exact rises (ordered.2 C.output out)

def UniqueNot (gs : List Gate) := ∀ i j : Fin gs.length, (gs.get i).op = GateOp.not → (gs.get j).op = GateOp.not → i = j

theorem countOfUnique (gs : List Gate) (huniq : UniqueNot gs) : gs.countP inverter ≤ 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.countP_cons]
    by_cases hg : g.op = GateOp.not
    · have hrest : gs.countP inverter = 0 := by
        rw [List.countP_eq_zero]
        intro t ht
        obtain ⟨idx,rfl⟩ := List.mem_iff_get.1 ht
        intro ht
        have eq := huniq ⟨0,by simp⟩ ⟨idx.val+1,by simp [idx.isLt]⟩ hg ((inv_true _).1 ht)
        simp at eq
      simp [(inv_true g).2 hg,hrest]
    · have hle := ih (fun i j hi hj => by
        have eq := huniq ⟨i.val+1,by simp [i.isLt]⟩ ⟨j.val+1,by simp [j.isLt]⟩ hi hj
        exact Fin.ext (by simpa using congrArg Fin.val eq))
      have hgnf : inverter g = false := Bool.eq_false_iff.2 (fun hh => hg ((inv_true g).1 hh))
      simp [hgnf,hle]

theorem uniqueOfCount (gs : List Gate) (hc : gs.countP inverter ≤ 1) : UniqueNot gs := by
  induction gs with
  | nil => intro i; exact Fin.elim0 i
  | cons g gs ih =>
    intro i j
    rw [List.countP_cons] at hc
    have rest : gs.countP inverter ≤ 1 := by split at hc <;> omega
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · intros; rfl
    · intro hg hb
      have h := (inv_true g).2 hg
      have ht : 0 < gs.countP inverter := List.countP_pos_iff.mpr ⟨gs.get b,List.get_mem _ _,(inv_true _).2 hb⟩
      rw [if_pos h] at hc; omega
    · intro ha hg
      have h := (inv_true g).2 hg
      have ht : 0 < gs.countP inverter := List.countP_pos_iff.mpr ⟨gs.get a,List.get_mem _ _,(inv_true _).2 ha⟩
      rw [if_pos h] at hc; omega
    · intro ha hb
      exact congrArg Fin.succ (ih rest a b ha hb)

theorem unique {n m : Nat} (pin : Fin n) (v : Fin n → Fin m) (C : Circuit) (hc : UniqueNot C.gates) :
    UniqueNot (restrictTo pin v C).gates := uniqueOfCount _ (by rw [notCount]; exact countOfUnique _ hc)

end PEqualNP.Outside.L_meta_120940.TwinRestriction

namespace PEqualNP.Outside.L_meta_120940.TwinExpansion

open PEqualNP.CircuitLowerBounds

def wire {m n : Nat} (v : Fin m → Fin (n + 1)) (i : Nat) : Nat :=
  if h : i < m then (v ⟨i, h⟩).val else n + 1 + (i - m)

def rewire {m n : Nat} (v : Fin m → Fin (n + 1)) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wire v)⟩

def mergedInputs {n : Nat} (a b : Fin n) (x : Fin n → Bool) : List Bool :=
  List.ofFn x ++ [x a || x b]

def values {m n : Nat} (v : Fin m → Fin (n + 1)) (p : List Bool) (i : Fin m) : Bool :=
  p.getD (v i).val false

def expand {m n : Nat} (a b : Fin n) (v : Fin m → Fin (n + 1)) (C : Circuit) : Circuit :=
  ⟨⟨.or, [a.val,b.val]⟩ :: C.gates.map (rewire v), wire v C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read {m n : Nat} (v : Fin m → Fin (n + 1)) (p suffix : List Bool)
    (hp : p.length = n + 1) (i : Nat) :
    (p ++ suffix).getD (wire v i) false = (List.ofFn (values v p) ++ suffix).getD i false := by
  by_cases h : i < m
  · simp only [wire, dite_eq_left h]
    rw [List.getD_append _ _ _ _ (by rw [hp]; exact (v ⟨i,h⟩).isLt)]
    rw [List.getD_append _ _ _ _ (by simpa using h)]
    rw [List.getD_eq_getElem (List.ofFn (values v p)) false (by simpa using h)]
    simp [values]
  · simp only [wire, dite_eq_right h]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp [hp]

theorem folds {m n : Nat} (v : Fin m → Fin (n + 1)) (p : List Bool) (hp : p.length = n + 1)
    (gates : List Gate) (suffix : List Bool) (i : Nat) :
    ((gates.map (rewire v)).foldl step (p ++ suffix)).getD (wire v i) false =
    (gates.foldl step (List.ofFn (values v p) ++ suffix)).getD i false := by
  induction gates generalizing suffix with
  | nil => exact read v p suffix hp i
  | cons g gs ih =>
    have hg : ((rewire v g).inputs.map fun j => (p ++ suffix).getD j false) =
        g.inputs.map (fun j => (List.ofFn (values v p) ++ suffix).getD j false) := by
      simp only [rewire, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro j _
      exact read v p suffix hp j
    simp only [List.map_cons, List.foldl_cons, step]
    rw [hg]
    change ((gs.map (rewire v)).foldl step ((p ++ suffix) ++ _)).getD _ _ = _
    rw [List.append_assoc, List.append_assoc]
    exact ih _

theorem valuesMerged {m n : Nat} (a b : Fin n) (v : Fin m → Fin (n + 1)) (x : Fin n → Bool) (i : Fin m) :
    values v (mergedInputs a b x) i = if h : (v i).val < n then x ⟨(v i).val,h⟩ else x a || x b := by
  unfold values mergedInputs
  by_cases h : (v i).val < n
  · rw [dite_eq_left h, List.getD_append _ _ _ _ (by simpa using h)]
    rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · rw [dite_eq_right h, List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    have e : (v i).val = n := by have := (v i).isLt; omega
    simp [e]
theorem eval {m n : Nat} (a b : Fin n) (v : Fin m → Fin (n + 1)) (C : Circuit)
    (x : Fin n → Bool) :
    (expand a b v C).eval (List.ofFn x) = C.eval (List.ofFn (values v (mergedInputs a b x))) := by
  have initial : step (List.ofFn x) ⟨.or,[a.val,b.val]⟩ = mergedInputs a b x := by
    simp [step, mergedInputs, GateOp.eval]
  have hp : (mergedInputs a b x).length = n + 1 := by simp [mergedInputs]
  have sim := folds v _ hp C.gates [] C.output
  simp only [List.append_nil] at sim
  change ((⟨GateOp.or,[a.val,b.val]⟩ :: C.gates.map (rewire v)).foldl step (List.ofFn x)).getD _ _ = _
  rw [List.foldl_cons, initial]
  exact sim

theorem size {m n : Nat} (a b : Fin n) (v : Fin m → Fin (n + 1)) (C : Circuit) :
    (expand a b v C).gates.length = C.gates.length + 1 := by simp [expand]

theorem monotone {m n : Nat} (a b : Fin n) (v : Fin m → Fin (n + 1)) (C : Circuit)
    (legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ (expand a b v C).gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hm
  · simp
  · obtain ⟨old, h, rfl⟩ := List.mem_map.mp hm
    simpa [rewire] using legal old h

def lastPair : Fin 7 → Fin 9 := ![0,1,2,3,4,5,8]

theorem lastValues (x : Fin 8 → Bool) :
    values lastPair (mergedInputs 6 7 x) = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6 || x 7] := by
  funext i
  fin_cases i <;> rfl

theorem evalLast (C : Circuit) (x : Fin 8 → Bool) :
    (expand 6 7 lastPair C).eval (List.ofFn x) = C.eval (List.ofFn ![x 0,x 1,x 2,x 3,x 4,x 5,x 6 || x 7]) := by
  rw [eval, lastValues]

end PEqualNP.Outside.L_meta_120940.TwinExpansion

namespace PEqualNP.Outside.L_meta_120940.TwinTransfer

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def Replacement {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ C : Circuit, FanInTwo C → TwinRestriction.UniqueNot C.gates →
    (∀ x, C.eval (List.ofFn x) = f x) →
    ∃ D : Circuit, (∀ g ∈ D.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
      D.gates.length ≤ C.gates.length ∧ ∀ x, D.eval (List.ofFn x) = f x

end PEqualNP.Outside.L_meta_120940.TwinTransfer

namespace PEqualNP.Outside.L_meta_120940.Transfer

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity TwinTransfer

theorem labeled {n m : Nat} (F : (Fin n → Bool) → Bool) (f : (Fin m → Bool) → Bool)
    (pin mate : Fin n) (project : Fin n → Fin m) (lift : Fin m → Fin (n+1))
    (quotient : Replacement f) (pinZero : ∀ y, F (TwinRestriction.pad pin project y) = f y)
    (split : ∀ x, f (TwinExpansion.values lift (TwinExpansion.mergedInputs mate pin x)) = F x)
    (lo hi apart : Fin n → Bool) (up : ∀ i, lo i ≤ hi i)
    (otherInputs : ∀ i, i ≠ pin → lo i = hi i)
    (rises : ¬ F hi ≤ F lo) (apartOutput : F apart ≠ apart pin) : Replacement F := by
  intro C legal uniq computes
  let reduced := TwinRestriction.restrictTo pin project C
  have reducedCorrect (y : Fin m → Bool) : reduced.eval (List.ofFn y) = f y :=
    (TwinRestriction.eval pin project C legal y).trans ((computes _).trans (pinZero y))
  obtain ⟨D,monotone,cost,correct⟩ := quotient reduced (TwinRestriction.fan pin project C legal)
    (TwinRestriction.unique pin project C uniq) reducedCorrect
  have saves := TwinRestriction.smaller pin project C legal (TwinRestriction.countOfUnique _ uniq)
    lo hi apart up otherInputs (by simpa only [computes] using rises)
    (by simpa only [computes] using apartOutput)
  refine ⟨TwinExpansion.expand mate pin lift D, TwinExpansion.monotone _ _ _ D monotone, ?_, ?_⟩
  · rw [TwinExpansion.size]
    change reduced.gates.length < C.gates.length at saves
    omega
  · intro x
    exact (TwinExpansion.eval mate pin lift D x).trans ((correct _).trans (split x))

def listed {n : Nat} (es : List Nat) (x : Fin n → Bool) : Bool := decide
  (∃ i < es.length / 2, (List.ofFn x).getD (es.getD (2*i) 0) false = true ∧
    (List.ofFn x).getD (es.getD (2*i+1) 0) false = true)

def seven : List Nat := [0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6]
def eight : List Nat := [0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7]
def project : Fin 8 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6, 6]
def lift : Fin 7 → Fin 9 := ![0, 1, 2, 3, 4, 5, 8]
def lo : Fin 8 → Bool := fun i => decide (i = 0)
def hi : Fin 8 → Bool := fun i => decide (i = 0 ∨ i = 7)
def apart : Fin 8 → Bool := fun i => decide (i = 0 ∨ i = 6)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem fixedZero : ∀ y, listed eight (TwinRestriction.pad 7 project y) = listed seven y := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem merged : ∀ x : Fin 8 → Bool, listed seven (TwinExpansion.values lift (TwinExpansion.mergedInputs 6 7 x)) =
    listed eight x := by decide +kernel

theorem oldGraph : Replacement (n:=7) (listed seven) := by
  intro C legal uniq computes
  obtain ⟨gs,o,fit,size,spec⟩ := PEqualNP.Outside.L_meta_120940.Minor.predecessor C.gates C.output
    (fun g hg => ⟨(legal g hg).1,(legal g hg).2⟩) uniq computes
  exact ⟨⟨gs,o⟩,fit,size,spec⟩

theorem noSaving : Replacement (n:=8) (listed eight) :=
  labeled (listed eight) (listed seven) 7 6 project lift oldGraph fixedZero merged lo hi apart
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_meta_120940.Transfer

open PEqualNP.Outside.L_meta_120940.Transfer in
theorem PEqualNP.Outside.L_meta_120940 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gs o fit uniq spec
  obtain ⟨D,valid,size,correct⟩ := noSaving ⟨gs,o⟩
    (fun g hg => ⟨(fit g hg).1,(fit g hg).2⟩) uniq spec
  exact ⟨D.gates,D.output,valid,size,correct⟩
