# 下确界为一，却没有最佳的二进幂表示

本项目使用 Lean 4.19.0 和 Mathlib v4.19.0 形式化 `dyadic-note` 的主定理。完整陈述见 [Dyadic.main](Dyadic/Main.lean)，定义见 [Dyadic/Basic.lean](Dyadic/Basic.lean)。

## 主定理

存在重排可计算实数 $0<x<1$。把满足下式的全定义可计算函数 $f:\mathbb N\to\mathbb N$ 称为 $x$ 的一个名字。

$$
x=\sum_{i=0}^{\infty}2^{-f(i)},\qquad
u_f(k)=\#\{i:f(i)=k\},\qquad
\rho(f)=\limsup_{k\to\infty}u_f(k)^{1/k}.
$$

这个实数同时满足

* 所有名字的增长率的下确界为 $1$。
* 每个名字都满足 $\rho(f)>1$，所以没有名字达到这个下确界。
* 存在严格递增的可计算函数 $h$，第 $h(j)$ 个二进位恰好记录第 $j$ 台程序在输入 $j$ 上是否停机。

`Reordered x` 要求某个名字有可计算的分层尾界 $m$。对任意 $n,t$，从 $k=m(n)$ 到 $k=t-1$ 的分层质量至多为 $2^{-n}$。各项非负，这也控制整个无限尾和。代码使用 $m(n)=2n+C$。

## 如何复查

安装能够读取 `lean-toolchain` 的 Lean 工具链管理器后，在仓库根目录运行

```sh
lake update
lake exe cache get
lake build
lake env lean Dyadic.lean
```

入口文件打印主定理及其公理依赖，预期输出包括

```text
'Dyadic.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dyadic.halt_not_computable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 证明路线

这份形式化给出同一存在定理的另一种构造。它保留了札记中的分块和有限例外方法，改用有穷前缀可以见证的网格条件。它没有逐行形式化原文的交错调度，也不涉及第 6 节的共同子列引理。

### 1. 先定义数，再考察它的名字

[Effective.lean](Dyadic/Effective.lean) 使用 Mathlib 的部分递归程序编号。以 $j=\operatorname{pair}(e,i)$ 表示第 $e$ 列的第 $i$ 块。令 $K_j=2^{j+7}$，$A_j=\lfloor K_j/(e+4)\rfloor$，$L_j=2^{A_j}$。程序 $e$ 在某个输入 $(K_j,n)$ 上输出 $v\ge 2$ 且 $v\bmod(4L_j)=2r$，就称该块观察到了 $r$。

第 $r$ 份付款需要 $r<L_j$，同列所有先前块均已观察到全部所需值，且当前块已经观察到 $0,\ldots,r$。这些条件只有有限多项，`paid_re` 证明付款可以半判定。以 $a_j$ 表示付款份数，$b_j$ 表示对角停机集的指示值。[Digits.lean](Dyadic/Digits.lean) 处理的实数是

$$
x=\tfrac12 + \sum_{j\ge 0}\bigl(a_j2^{-K_j}+2^{-(K_j+2)}+b_j2^{-(K_j+3)}\bigr).
$$

### 2. 任何真实名字都会迫使一整列完成

给定名字 $f$，`index_exists` 提供计算 $\lfloor 2^{K+1} S_f(n)\rfloor$ 的程序编号，其中 $S_f(n)$ 是前 $n$ 项之和。固定的第 $K_j+2$ 位使 $x$ 严格落在一个网格区间内部，其编号模 $4L_j$ 恰好为 $2a_j$。

因此，如果同列先前块已完成而 $a_j<L_j$，足够长的前缀就会见证第 $a_j$ 份付款，与它是第一份未发生的付款矛盾。[Diagonal.lean](Dyadic/Diagonal.lean) 将各个见证前缀按长度排序，得到 $L_j$ 段互不相交、质量至少为 $2^{-(K_j+1)}$ 的增量。

### 3. 证明严格下界，再逼近 1

[Rate.lean](Dyadic/Rate.lean) 用辅助权重 $a^{-f(i)}$ 估计这批增量。如果增长率严格小于 $2^{1/(e+4)}$，便可选取 $\max(1,\rho(f))<b<a<2^{1/(e+4)}$。用 $u_f(k)\le Cb^k$ 可知辅助权重总和有界，但上述每一块都会给出下界 $L_j a^{-(K_j+1)}$，随块号增长而无界。

[Upper.lean](Dyadic/Upper.lean) 对每个 $d>0$ 构造一个名字，使充分大的 $k$ 满足 $u_f(k)\le 2^{\lfloor k/d\rfloor}$。前 $2d$ 列中每列至多有一个非空未完成块。将这有限个块号作为程序常量后，其余低列的非空块都可合并为单项。只用到了对每个 $d$ 存在相应的程序。

初始质量 $1/2$ 拆为 $\sum_n2^{-(n+2)}$。每个候选证书分配两个输出位置。成功时输出原有的一项和新增的一项，失败时把原有的一项平分。这样始终产生全定义函数。最后 [Main.lean](Dyadic/Main.lean) 对 $d$ 取极限，并取 $d=2$ 得到可计算尾界。
