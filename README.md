# A131178 的连分数恒等式(修正形式)

来源是 OEIS [A131178](https://oeis.org/A131178)。序列由 Wenjin Woan 于 2007 年 10 月 31 日提交。下面证明的命题来自 Sergei N. Gladkovskii 于 2013 年 11 月 19 日写下的猜想，并按与序列相符的形式陈述。

## 命题

在 $`\mathbb{Q}[[x]]`$ 中讨论形式幂级数。定义数列 $`(a_n)_{n\ge 0}`$ 如下：

```math
a_0=0,\qquad a_1=1,
```

并且对每个整数 $`n\ge 1`$，

```math
a_{n+1}=2a_n+\frac12\sum_{k=0}^{n}\binom{n}{k}a_k a_{n-k}.
```

对 $`n\ge 1`$，$`a_n`$ 就是 A131178 的第 $`n`$ 项。令

```math
d_j=1-2jx,\qquad \alpha_k=(k+1)(k+2)x^2.
```

存在唯一的一族级数 $`(T_k)_{k\ge 0}`$，满足 $`T_k(0)=1`$，并且

```math
T_k=1-\frac{\alpha_k}{\alpha_k-2d_{k+1}d_{k+2}/T_{k+1}}.
```

要证明的命题是：对每个整数 $`n\ge 0`$，

```math
[x^n]\frac{T_0}{1-2x}=a_{n+1}.
```

等价地，

```math
\sum_{n\ge 0}a_n x^n=\frac{x\,T_0}{1-2x}.
```

## 证明

### 1. 生成函数

令

```math
A=\sum_{n\ge 0}a_n\frac{x^n}{n!}.
```

由 $`a_0=0`$ 得 $`A(0)=0`$。把递推写成系数形式，得到

```math
A'=1+2A+\frac12 A^2.
```

令 $`\psi=A'`$。则 $`\psi(0)=1`$。对上式求导，

```math
\psi'=2\psi+A\psi=\psi(2+A).
```

又因为 $`\psi=1+2A+\frac12 A^2`$，

```math
\psi^2=\psi+2A\psi+\frac12 A^2\psi.
```

### 2. 微分阶梯

对 $`k\ge 0`$ 定义

```math
\varphi_k=\frac{\psi A^k}{k!}.
```

于是 $`\varphi_0=\psi`$，并且

```math
\varphi_0'=2\varphi_0+\varphi_1.
```

对 $`m\ge 0`$，

```math
\bigl(\psi A^{m+1}\bigr)'=\psi(2+A)A^{m+1}+(m+1)\psi^2 A^m.
```

把 $`\psi^2=\psi+2A\psi+\frac12 A^2\psi`$ 代入，

```math
(m+1)\psi^2 A^m=(m+1)\psi A^m+2(m+1)\psi A^{m+1}+\frac{m+1}{2}\psi A^{m+2},
```

所以

```math
\bigl(\psi A^{m+1}\bigr)'=(m+1)\psi A^m+2(m+2)\psi A^{m+1}+\frac{m+3}{2}\psi A^{m+2}.
```

两边除以 $`(m+1)!`$。因为

```math
\frac{m+3}{2(m+1)!}=\frac{(m+2)(m+3)}{2(m+2)!},
```

得到

```math
\varphi_{m+1}'=\varphi_m+2(m+2)\varphi_{m+1}+\lambda_{m+2}\varphi_{m+2},
```

其中 $`\lambda_j=j(j+1)/2`$。因此对每个 $`k\ge 1`$，

```math
\varphi_k'=\varphi_{k-1}+2(k+1)\varphi_k+\lambda_{k+1}\varphi_{k+1}.
```

### 3. Stieltjes 表

令

```math
H_{k,n}=n!\,[x^n]\varphi_k.
```

因为 $`A(0)=0`$ 且 $`\psi(0)=1`$，所以当 $`n<k`$ 时 $`H_{k,n}=0`$，并且 $`H_{k,k}=1`$。又 $`\varphi_0=A'`$，所以

```math
H_{0,n}=a_{n+1}.
```

比较第 2 节两边 $`x^n`$ 的系数并乘以 $`n!`$，得到

```math
H_{0,n+1}=2H_{0,n}+\lambda_1 H_{1,n},
```

以及对 $`k\ge 1`$，

```math
H_{k,n+1}=H_{k-1,n}+2(k+1)H_{k,n}+\lambda_{k+1}H_{k+1,n}.
```

这里 $`\lambda_1=1`$。

### 4. 行生成函数

令

```math
S_k=\sum_{n\ge 0}H_{k,n}x^n.
```

第 3 节的递推等价于

```math
S_0=1+2xS_0+\lambda_1 x S_1,
```

```math
S_{k+1}=xS_k+2(k+2)xS_{k+1}+\lambda_{k+2}xS_{k+2}.
```

由 $`n<k`$ 时 $`H_{k,n}=0`$ 以及 $`H_{k,k}=1`$，可写 $`S_k=x^k U_k`$，其中 $`U_k(0)=1`$。代入后得到

```math
U_0=1+2xU_0+\lambda_1 x^2 U_1,
```

```math
U_{k+1}=U_k+2(k+2)xU_{k+1}+\lambda_{k+2}x^2 U_{k+2}.
```

### 5. Jacobi 连分数

令 $`J_0=U_0`$，并对 $`k\ge 1`$ 令 $`J_k=U_k/U_{k-1}`$。每个 $`J_k`$ 的常数项都是 1。

由 $`U_0=1+2xU_0+\lambda_1 x^2 U_1`$ 除以 $`U_0`$，

```math
J_0=\frac{1}{1-2x-\lambda_1 x^2 J_1}.
```

由 $`U_{k+1}=U_k+2(k+2)xU_{k+1}+\lambda_{k+2}x^2 U_{k+2}`$ 除以 $`U_k`$，

```math
J_{k+1}=1+2(k+2)xJ_{k+1}+\lambda_{k+2}x^2 J_{k+1}J_{k+2},
```

即

```math
J_{k+1}=\frac{1}{1-2(k+2)x-\lambda_{k+2}x^2 J_{k+2}}.
```

因此对每个 $`k\ge 0`$，

```math
J_k=\frac{1}{1-2(k+1)x-\lambda_{k+1}x^2 J_{k+1}}.
```

同时 $`J_0=U_0=S_0`$，所以

```math
J_0=\sum_{n\ge 0}H_{0,n}x^n=\sum_{n\ge 0}a_{n+1}x^n.
```

常数项非零的级数可逆。$`\lambda_{k+1}x^2`$ 的常数项和一次项都是 0，所以 $`J_k`$ 的每个系数只依赖 $`J_{k+1}`$ 的较低次系数。满足上述方程且常数项为 1 的级数族是唯一的。

### 6. 级数 $`T_k`$

令

```math
T_k=d_{k+1}J_k.
```

则 $`T_k(0)=1`$。第 5 节的方程可以写成

```math
J_k\bigl(d_{k+1}-\lambda_{k+1}x^2 J_{k+1}\bigr)=1.
```

由 $`J_{k+1}=T_{k+1}/d_{k+2}`$，

```math
\lambda_{k+1}x^2 J_{k+1}=\frac{\lambda_{k+1}x^2}{d_{k+2}}T_{k+1}.
```

令

```math
\rho_k=\frac{\lambda_{k+1}x^2}{d_{k+1}d_{k+2}}.
```

则

```math
d_{k+1}-\lambda_{k+1}x^2 J_{k+1}=d_{k+1}\bigl(1-\rho_k T_{k+1}\bigr).
```

代回并乘以 $`d_{k+1}`$，得到

```math
T_k\bigl(1-\rho_k T_{k+1}\bigr)=1,
```

即

```math
T_k=\frac{1}{1-\rho_k T_{k+1}}.
```

又 $`d_1=1-2x`$，所以

```math
J_0=\frac{T_0}{1-2x}.
```

结合第 5 节，

```math
[x^n]\frac{T_0}{1-2x}=a_{n+1}.
```

### 7. 与命题中的递推相同

因为 $`2\lambda_{k+1}=(k+1)(k+2)`$，所以 $`\alpha_k=2\lambda_{k+1}x^2`$，从而

```math
\rho_k=\frac{\alpha_k}{2d_{k+1}d_{k+2}}.
```

命题中的单步公式是

```math
T_k=1-\frac{\alpha_k}{\alpha_k-2d_{k+1}d_{k+2}/T_{k+1}}.
```

记 $`N=2d_{k+1}d_{k+2}/T_{k+1}`$。因为 $`T_{k+1}(0)=1`$，所以 $`N(0)=2`$。又 $`\alpha_k(0)=0`$，所以 $`N-\alpha_k`$ 的常数项是 2，因而可逆。此时

```math
1-\frac{\alpha_k}{\alpha_k-N}=1+\frac{\alpha_k}{N-\alpha_k}=\frac{N}{N-\alpha_k}.
```

另一方面，

```math
\rho_k T_{k+1}=\frac{\alpha_k}{N},
```

所以

```math
1-\rho_k T_{k+1}=\frac{N-\alpha_k}{N},
```

从而

```math
\frac{1}{1-\rho_k T_{k+1}}=\frac{N}{N-\alpha_k}.
```

因此第 6 节构造的 $`T_k`$ 满足命题中的递推。$`\rho_k`$ 的常数项和一次项都是 0，所以这个递推唯一确定一族常数项为 1 的级数。命题得证。

由 $`a_0=0`$，对 $`n\ge 1`$ 还有

```math
[x^n]\frac{x\,T_0}{1-2x}=a_n.
```

## Lean

以上命题和证明已经在 Lean 4 中逐步形式化，工具链是 `leanprover/lean4:v4.37.1`。数列 $`(a_n)`$ 对应 `a`，命题中的 $`T_k`$ 对应 `oeisT`。主定理在 [`A131178/Main.lean`](A131178/Main.lean)：

- `gladkovskii_oeis`：$`[x^n]T_0/(1-2x)=a_{n+1}`$。
- `gladkovskii_conjecture`：$`[x^n]\bigl(xT_0/(1-2x)\bigr)=a_n`$。

在仓库根目录执行 `lake build`。内核接受全部文件后，即确认这两个等式对所有自然数成立。
